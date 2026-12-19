-- Unpacked multi-segment (D = 3, S = 8, slotBits = 8, packBits = 0) Keccak sponge batch (`spCaller6Multi`;
-- `rf6`: the input end stops after its eight slot rounds on a bit-linear claim `BitTrue6`, no slices)
-- in the doom calculus, plus its schedule `Follows` and `Stmt.noCommit` proofs. Purely Shape-B-local twin
-- of `Lvm6KSponge`.
import Lvm6KMultiHeadB
import Lvm6QKFollow
import Lvm6FormatP17B

set_option autoImplicit false

namespace Lvm6.KBB

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (laneWord inState lane_inState laneWord_inState roundsFrom sbit)
open Lvm.E2V Lvm.E2T Lvm6.K Lvm6.KPack Lvm6.QK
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

/-- **A bit-linear claim on a column** (`rf6`): `Σ_{z<64} om_z · Σ_x eq(pt, x)·bit_z(q x) = v` on the `2^n` words of
`q`, with 64 weights `om` (the claim the eight slot rounds end on; it enters the Frobenius switch as it is, no
slice is sent). -/
def BitTrue6 (n : ℕ) (q : ℕ → K) (pt om : List E2) (v : E2) : Prop :=
  pt.length = n ∧ om.length = 64 ∧
    ∑ z ∈ range 64, om.getD z 0 * ∑ x ∈ range (2 ^ n), eqAtF pt x * bitF ((q x).toBitVec.getLsbD z) = v

/-- The 64 weights of the sponge's bit claim at the slot point `lv`: `ω_z = spWtB r_seg w lv z`. -/
def spOmB (claim : KClaim E2) (lv : List E2) : List E2 :=
  (List.range 64).map (spWtB (claim.point.drop h) claim.weights lv)

theorem spOmB_length (claim : KClaim E2) (lv : List E2) : (spOmB h claim lv).length = 64 := by
  simp [spOmB]

theorem spOmB_getD (claim : KClaim E2) (lv : List E2) {z : ℕ} (hz : z < 64) :
    (spOmB h claim lv).getD z 0 = spWtB (claim.point.drop h) claim.weights lv z := by
  rw [List.getD_eq_getElem _ _ (by rw [spOmB_length]; exact hz)]
  simp [spOmB]

theorem final_spFB (col : ℕ → K) (claim : KClaim E2) (hshape : ClaimShapeB h claim)
    {lv : List E2} (hlv : lv.length = 8) (value : E2)
    (hb : BitTrue6 (h + 8) col (claim.point.take h ++ lv) (spOmB h claim lv) value) :
    value = FsFB h col claim lv := by
  have ha : (claim.point.take h).length = h := by simp [hshape.1]
  rw [FsFB, cubeSumF_full _ hlv, ← hb.2.2]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hz' := Finset.mem_range.1 hz
  rw [spOmB_getD h claim lv hz', spWtB_eq h claim _ hz', slices_eqFB h col ha hlv z]

end EndB

/-! ## The unpacked multi-segment sponge programs -/

/-- What shape B's input end returns (`rf6`): the bit-linear claim the eight slot rounds end on. Nothing is read
after the rounds: the claim goes to the Frobenius switch. -/
structure EndOutB where
  /-- The input opening's challenges (the 8 slot coordinates). -/
  ϱ : List E2
  /-- The point of the bit claim (`h + 8` coordinates: instance, then slot). -/
  pt : List E2
  /-- The 64 weights `ω_z` of the bit claim (`spOmB`). -/
  om : List E2
  /-- The claimed value `Σ_z ω_z·s_z(pt)` (the slot rounds' end value). -/
  v : E2

/-- Unpacked multi-segment sponge input end (`rf6`: `8` plain slot rounds, then the bit-linear claim
`Σ_z ω_z·s_z(ρ' ‖ σ) = v` with `ω_z = spWtB r_seg' w σ z`; no slice is read). **The wiring's last 8 rounds ride the
slot rounds** (`8 × R(2,2)`, `E(1)`): the rounds run on the sponge's claim plus `ρ·`(the wiring's running claim);
then the wiring's end value `w_fin` is read and `ρ·w_fin` taken off: what is left is the sponge's bit claim. The
verifier computes neither part (the bit claim goes to the Frobenius switch, the wiring's end to the typed end), so
one read splits the sum, with no challenge: if the rounds' end value is wrong, the bit claim or the wiring's end
claim is false. -/
def spongeEnd6Multi (h : ℕ) (claim : KClaim E2) (s : RideSt) : VerifierProgram (EndOutB × RideOut) :=
  sumcheckE2 gC2 claim.value 3 (List.replicate 8 none) >>= fun lv ↦
  e2Read >>= fun wfin ↦
  pure (⟨lv.1, claim.point.take h ++ lv.1, spOmB h claim lv.1, lv.2 + s.ρ * wfin⟩,
    ⟨s.rx, s.γ, s.ry ++ lv.1, wfin⟩)

/-- What the multi-segment sponge caller of shape B returns: `r`, the lane point, the core's output. -/
abbrev SpOutB : Type := List E2 × List E2 × (HeadOut × EndOutB)

/-- Unpacked multi-segment sponge core (`D = 3, S = 8`, `packBits = 0`, unified `c_tot`), with what the typed riders
hand to the typed end. -/
def spongeCore6Multi (h : ℕ) (inst sl : List E2) : VerifierProgram ((HeadOut × EndOutB) × RideOut) :=
  kHead6Multi h inst sl >>= fun hd ↦ spongeEnd6Multi h hd.1.claim hd.2 >>= fun en ↦ pure ((hd.1, en.1), en.2)

/-- The caller draws `r` and the 9-coord `(r_seg:3, r_x:3, r_y:3)` start point `sl`, then runs the unified-`c_tot`
core. It returns the sponge's output and the typed riders' output. -/
def spCaller6Multi (h : ℕ) : VerifierProgram (SpOutB × RideOut) :=
  e2Samples gC1 h >>= fun r ↦
  gPoint gSegB 8 >>= fun sl ↦
  spongeCore6Multi h r sl >>= fun res ↦
  pure ((r, sl.drop 3, res.1), res.2)

theorem spCaller6Multi_eq (m : ℕ) :
    spCaller6Multi (m + 1) = (e2Samples gC1 (m + 1) >>= fun r ↦ gPoint gSegB 8 >>= fun sl ↦
      spongeCore6Multi (m + 1) r sl >>= fun res ↦
        pure ((r, sl.drop 3, res.1), res.2)) := rfl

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

/-- Claims left by `spCaller6Multi h` on `2 ^ (h + 8)` words of `sp` and `Y` (unified `c_tot`; `rf6`: the input
end's bit-linear claim). -/
def SpongeClaimsB (h _nt : ℕ) (sp : ℕ → K) (Y : ℕ → ℕ → K) (out : SpOutB) : Prop :=
  MidSumB h sp Y out.1 (out.2.2.1.sl.take 3) ((out.2.2.1.sl.drop 3).take 3) (out.2.2.1.sl.drop 6) =
      out.2.2.1.cout ∧
    BitTrue6 (h + 8) sp out.2.2.2.pt out.2.2.2.om out.2.2.2.v

/-- Lengths of `spCaller6Multi h`'s output (`sl` = `r_seg:3 ++ r_x:3 ++ r_y:3`). -/
def SpongeShapeB (h : ℕ) (out : SpOutB) : Prop :=
  out.1.length = h ∧ out.2.1.length = 6 ∧ out.2.2.1.sl.length = 9 ∧
    ClaimShapeB h out.2.2.1.claim ∧ out.2.2.2.ϱ.length = 8 ∧
    out.2.2.2.pt.length = h + 8 ∧ out.2.2.2.om.length = 64

variable {β : Type} {C : List Ev → Set β} [Finite β]

open Classical in
/-- The input end's spec with the wiring's last rounds: from a doomed claim true up to the wiring's carried value
to a doomed "the bit claim and the wiring's end claim are both true". -/
noncomputable def endSpecMulti (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1) (R : β → Prop)
    (qk : β → ℕ → K) (h : ℕ) (ride : TyRide β (h + 3 + 5)) (claim : KClaim E2) (hshape : ClaimShapeB h claim)
    (s : RideSt) (hs : s.ry.length = 13) :
    Spec (spongeEnd6Multi h claim s)
      (Doomed C (fun q ↦ ClaimTrueK (statesOfB (inState h (qk q)) 3) h claim (ride.carry q s) ∧ R q))
      (fun en hh ↦ en.1.ϱ.length = 8 ∧ en.1.pt.length = h + 8 ∧ en.1.om.length = 64 ∧
        en.2.rx = s.rx ∧ en.2.ry.length = rideY ∧
        Doomed C (fun q ↦ BitTrue6 (h + 8) (qk q) en.1.pt en.1.om en.1.v ∧ ride.EndTrue q en.2 ∧ R q) hh)
      εS 0 0 :=
  ((sumcheckGSpec (T := 0) hst hcard R
      (plainFamilyF_add (FsFB_plain h qk claim)
        (plainFamilyF_smul (fun _ ↦ s.ρ)
          (plainFamilyF_mono
            (plainFamilyF_shift s.ry
              (tCubeSumF_plainFamily rideY 2 (fun q ↦ ride.W q s.γ s.rx) (fun q ↦ ride.polyW q s.γ s.rx)))
            le_rfl (by rw [hs]; norm_num : 8 ≤ rideY - s.ry.length))))
      (count := 3) (by norm_num) (by norm_num) (g := gC2) (by norm_num) errG_c2 8 [] claim.value (by simp)).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv, hR⟩ ↦
      ⟨by rw [ClaimTrueK, ← FsFB_nil h (qk q) claim hshape, TyRide.carry, hv, List.append_nil], hR⟩)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun lv ↦
  if hy : lv.1.length = 8 then
    ((e2ReadSpec (T := 0) hst _ zero_le).mono
      (fun _ (hd : lv.1.length = 8 ∧ Doomed C _ _) ↦ hd.2) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind'
      fun wfin ↦
    (Spec.ret (Post := fun (en : EndOutB × RideOut) hh ↦ en.1.ϱ.length = 8 ∧ en.1.pt.length = h + 8 ∧
        en.1.om.length = 64 ∧ en.2.rx = s.rx ∧ en.2.ry.length = rideY ∧
        Doomed C (fun q ↦ BitTrue6 (h + 8) (qk q) en.1.pt en.1.om en.1.v ∧ ride.EndTrue q en.2 ∧ R q) hh)
      (⟨lv.1, claim.point.take h ++ lv.1, spOmB h claim lv.1, lv.2 + s.ρ * wfin⟩,
        ⟨s.rx, s.γ, s.ry ++ lv.1, wfin⟩)).mono
      (fun _ hd ↦ ⟨hy, by simp [hy, hshape.1], spOmB_length h claim lv.1, rfl, by simp [hs, hy],
        Doomed.mono hd fun q ⟨hb, he, hR⟩ ↦ ⟨by
          have h1 := final_spFB h (qk q) claim hshape hy _ hb
          have h2 : wfin = ride.W q s.γ s.rx (s.ry ++ lv.1) := he
          rw [List.nil_append, tCubeSumF_full rideY _ (by simp [hs, hy]), ← h2]
          linear_combination h1 - CharTwo.add_self_eq_zero (s.ρ * wfin), hR⟩⟩)
      (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hy hd.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl

abbrev CorePostB (h : ℕ) (sp : β → ℕ → K) (Y : β → ℕ → ℕ → K) (ride : TyRide β (h + 3 + 5)) (R : β → Prop)
    (r : List E2) (res : (HeadOut × EndOutB) × RideOut) (hist : List Ev) : Prop :=
  res.1.1.sl.length = 9 ∧ ClaimShapeB h res.1.1.claim ∧ res.1.2.ϱ.length = 8 ∧
    res.1.2.pt.length = h + 8 ∧ res.1.2.om.length = 64 ∧ res.2.rx.length = h + 3 + 5 ∧ res.2.ry.length = rideY ∧
    Doomed C (fun q ↦ MidSumB h (sp q) (Y q) r (res.1.1.sl.take 3) ((res.1.1.sl.drop 3).take 3)
        (res.1.1.sl.drop 6) = res.1.1.cout ∧
      BitTrue6 (h + 8) (sp q) res.1.2.pt res.1.2.om res.1.2.v ∧ ride.EndTrue q res.2 ∧ R q) hist

open Classical in
/-- The core's spec (head, then input end) with the typed riders: the relation gains "the riders' table is zero on
the cube", the claims gain the wiring's end claim. -/
noncomputable def coreSpecMulti (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1) (R : β → Prop)
    (sp : β → ℕ → K) (Y : β → ℕ → ℕ → K) (ys : β → List E2) (h : ℕ) (ride : TyRide β (h + 3 + 5))
    {r sl : List E2}
    (hY : ∀ q l, l < 25 → (ys q).getD l 0 = stepMleK h r (Y q l))
    (hr : r.length = h) (hsl : sl.length = 9) :
    Spec (spongeCore6Multi h r sl)
      (Doomed C (fun q ↦ HeadStartB h (inState h (sp q)) r sl (ys q) ∧
        ZeroOnF (ride.δ q) [] (h + 3 + 5) ∧ R q))
      (CorePostB (C := C) h sp Y ride R r) εS 0 0 :=
  (headSpecMulti hst hcard R (fun q ↦ inState h (sp q)) sp Y ys h ride
      (fun q m _ x l hl ↦ by
        show laneWord (inState h (sp q) (m + 1) x) l = _
        exact laneWord_inState h (sp q) (m + 1) x hl)
      hY hr hsl).bind' fun hd ↦
  if hh : hd.1.sl.length = 9 ∧ ClaimShapeB h hd.1.claim ∧ hd.2.rx.length = h + 3 + 5 ∧
      hd.2.ry.length = 13 then
    ((endSpecMulti hst hcard
        (fun q ↦ MidSumB h (sp q) (Y q) r (hd.1.sl.take 3) ((hd.1.sl.drop 3).take 3) (hd.1.sl.drop 6) =
          hd.1.cout ∧ R q)
        sp h ride hd.1.claim hh.2.1 hd.2 hh.2.2.2).mono
      (fun _ hp ↦ hp.2.2.2.2) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun en ↦
    (Spec.ret (Post := CorePostB (C := C) h sp Y ride R r) ((hd.1, en.1), en.2)).mono
      (fun _ hp ↦ ⟨hh.1, hh.2.1, hp.1, hp.2.1, hp.2.2.1, by rw [hp.2.2.2.1]; exact hh.2.2.1, hp.2.2.2.2.1,
        Doomed.mono hp.2.2.2.2.2 fun q ⟨hcol, hs, he, hR⟩ ↦ ⟨hs, he, hcol, hR⟩⟩)
      (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hh ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩) (fun _ _ h' ↦ h') le_rfl le_rfl
    le_rfl

abbrev SpPostB (h nt : ℕ) (sp : β → ℕ → K) (Y : β → ℕ → ℕ → K) (ride : TyRide β (h + 3 + 5)) (R : β → Prop)
    (out : SpOutB × RideOut) (hist : List Ev) : Prop :=
  SpongeShapeB h out.1 ∧ out.2.rx.length = h + 3 + 5 ∧ out.2.ry.length = rideY ∧
    Doomed C (fun q ↦ SpongeClaimsB h nt (sp q) (Y q) out.1 ∧ ride.EndTrue q out.2 ∧ R q) hist

open Classical in
/-- The caller's spec at `h = m + 1` with the typed riders (`spongeSpecMulti`'s witness). -/
noncomputable def spongeSpecMultiW (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1) (m nt : ℕ)
    (hnt : nt ≤ 25) (sp : β → ℕ → K) (Y : β → ℕ → ℕ → K) (ride : TyRide β (m + 1 + 3 + 5)) (R : β → Prop) :
    Spec (spCaller6Multi (m + 1))
      (Doomed C (fun q ↦ RegionValidB (m + 1) (sp q) ∧ Lvm.KG.OutRel (m + 1) nt (sp q) (Y q) ∧
        ZeroOnF (ride.δ q) [] (m + 1 + 3 + 5) ∧ R q))
      (SpPostB (C := C) (m + 1) nt sp Y ride R) εS 0 0 :=
  Spec.congr (spCaller6Multi_eq m).symm <|
  ((zeroSpecE2 (T := 0) hst hcard (g := gC1) (by norm_num)
      (fun q ↦ callDeltaB (m + 1) nt (sp q) (Y q))
      (fun q ↦ ZeroOnF (ride.δ q) [] (m + 1 + 3 + 5) ∧ R q) (n := m + 1 + 8) (m := m) (by omega)
      errG_c1).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hz, hzr, hR⟩ ↦
      ⟨(valid_of_callDeltaB_zero (m + 1) nt (sp q) (Y q) hnt hz).1,
        (valid_of_callDeltaB_zero (m + 1) nt (sp q) (Y q) hnt hz).2, hzr, hR⟩)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun r ↦
  if hr : r.length = m + 1 then
    -- These are candidate evaluations, fixed before sl. No prover value occurs in δ.
    let ys : β → List E2 := fun q ↦ (List.range 25).map fun l ↦ stepMleK (m + 1) r (Y q l)
    have getY (q : β) (l : ℕ) (hl : l < 25) : (ys q).getD l 0 = stepMleK (m + 1) r (Y q l) := by
      rw [List.getD_eq_getElem _ _ (by simp [ys, hl])]
      simp [ys]
    let δ := fun q ↦ startDeltaB (m + 1) (inState (m + 1) (sp q)) r (ys q)
    ((gPointSpec (T := 0) hst hcard (g := gSegB) (by norm_num) 8
        (ZeroAliveF δ (fun q ↦ ZeroOnF (ride.δ q) [] (m + 1 + 3 + 5) ∧ R q) 9) (errG 0 1)
        (fun acc q hq ↦ zeroAliveG_escape (g := 0) (by norm_num) δ _ 9 acc q hq)
        εS_lt_one (grp_le (by unfold grpEps epsS; norm_num))).mono
      (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨_, hz, hR⟩ ↦ by
        obtain ⟨ho, hm⟩ := claims_of_zeroOnB (m + 1) (inState (m + 1) (sp q)) r (ys q) hz
        exact ⟨callDeltaB_zeroOn _ nt (sp q) (Y q) hr hnt ho hm
          (fun l hl ↦ (getY q l (lt_of_lt_of_le hl hnt)).symm), hR⟩)
      (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun sl ↦
    if hsl : sl.length = 9 then
      ((coreSpecMulti hst hcard R sp Y ys (m + 1) ride getY hr hsl).mono
        (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨⟨c, hc, hop⟩, hzr, hR⟩ ↦ by
          have hz := zeroOn_of_firstB (m + 1) (inState (m + 1) (sp q)) hr
            (show (sl.take 3).length = 3 by simp [hsl])
            (show ((sl.drop 3).take 3).length = 3 by simp [hsl])
            (show (sl.drop 6).length = 3 by simp [hsl]) c hop hc
          have hcat : sl.take 3 ++ (sl.drop 3).take 3 ++ sl.drop 6 = sl := by
            rw [List.append_assoc, show (6 : ℕ) = 3 + 3 from rfl, ← List.drop_drop,
              List.take_append_drop, List.take_append_drop]
          rw [hcat] at hz
          exact ⟨hsl.le, hz, hzr, hR⟩)
        (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun res ↦
      (Spec.ret (Post := SpPostB (C := C) (m + 1) nt sp Y ride R) ((r, sl.drop 3, res.1), res.2)).mono
        (fun _ hp ↦ ⟨⟨hr, by simp [hsl], hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1⟩,
          hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1,
          Doomed.mono hp.2.2.2.2.2.2.2 fun q ⟨⟨hcol, hs⟩, he, hR⟩ ↦ ⟨hcol, hs, he, hR⟩⟩)
        (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hd ↦ hsl hd.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hr hd.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl

/-- **The sponge caller with the typed riders** (`h ≥ 5, nt ≤ 25`): the relation is "the region is valid, the
outputs are `Y`, and the riders' table is zero on the cube"; the claims left are the sponge's and the wiring's end
claim. -/
theorem spongeSpecMulti (h nt : ℕ) (hh : 5 ≤ h) (hnt : nt ≤ 25)
    {β : Type} [Finite β] (C : List Ev → Set β) (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1)
    (sp : β → ℕ → K) (Y : β → ℕ → ℕ → K) (ride : TyRide β (h + 3 + 5)) (R : β → Prop) :
    Nonempty (Spec (spCaller6Multi h)
      (Doomed C (fun q ↦ RegionValidB h (sp q) ∧ Lvm.KG.OutRel h nt (sp q) (Y q) ∧
        ZeroOnF (ride.δ q) [] (h + 3 + 5) ∧ R q))
      (SpPostB (C := C) h nt sp Y ride R) εS 0 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, h = m + 1 := ⟨h - 1, by omega⟩
  exact ⟨spongeSpecMultiW hst hcard m nt hnt sp Y ride R⟩

/-! ## Schedule `Follows` and `Stmt.noCommit` -/

/-- One A-layer's items (`κ + 3` instance rounds, 9 position rounds of degree 2, the pivot `E(2) G(2)`). -/
def layerItemsA (κ : ℕ) : List Item :=
  rep (κ + 3) (rnd 2 2) ++ rep 9 (rnd 2 2) ++ [.E 2, .G 2]

/-- The items of the A-layer that hosts the typed riders' start (`layerR`): `τ′` and `μ`, the instance rounds, 5
position rounds of degree 3, `E(3) G(2) G(1)` (`rideTurn`), 4 position rounds of degree 2, the pivot. -/
def layerItemsR (κ : ℕ) : List Item :=
  rep 5 [.G 1] ++ [.G 1] ++ rep (κ + 3) (rnd 2 2) ++ rep 5 (rnd 3 2) ++ [.E 3, .G 2, .G 1] ++
    rep 4 (rnd 2 2) ++ [.E 2, .G 2]

/-- Multi-segment head items: `c_tot`, then the three A-layers, the middle one hosting the riders' start. -/
def headCoreItemsB (κ : ℕ) : List Item :=
  [.E 1] ++ (layerItemsA κ ++ (layerItemsR κ ++ layerItemsA κ))

/-- Unpacked multi-segment sponge core items: head, 8 slot rounds, the wiring's end value (`rf6`: no slices). -/
def coreItemsB (κ : ℕ) : List Item :=
  headCoreItemsB κ ++ (rep 8 (rnd 2 2) ++ [.E 1])

/-- Multi-segment sponge caller + core items (`h` instance coords, 9-coord `G(4) D(8)` group, core). -/
def spItemsB (h : ℕ) : List Item :=
  rep h [.G 1] ++ [.G 4, .D 8] ++ coreItemsB h

theorem layerItemsA_eq (κ : ℕ) : layerItemsA κ =
    rep (κ + 3) (rnd 2 2) ++ (rep 9 (rnd 2 2) ++ ([.E 2] ++ [.G 2])) := by
  simp only [layerItemsA, List.append_assoc, List.cons_append, List.nil_append]

theorem layerItemsR_eq (κ : ℕ) : layerItemsR κ =
    (rep 5 [.G 1] ++ [.G 1]) ++ (rep (κ + 3) (rnd 2 2) ++ (rep 5 (rnd 3 2) ++
      (([.E 3] ++ ([.G 2] ++ [.G 1])) ++ (rep 4 (rnd 2 2) ++ ([.E 2] ++ [.G 2]))))) := by
  simp only [layerItemsR, List.append_assoc, List.cons_append, List.nil_append]

/-- Control of `layerItemsA` at `κ = 13`. Positive: it is the format's A-layer `Lvm6.spongeLayerA 13` (the
items the ledger `Params17B` charges, also pinned through the whole sponge by `Lvm6PhBSp.spongePart_P17B`), of
`16 · 2 + 9 · 2 + 2 = 52` items. Negative: it is not the base's layer-1/2 items (9 position rounds of degree 3,
then `E(4) G(3)`). -/
theorem layerItemsA_ctl : layerItemsA 13 = Lvm6.spongeLayerA 13 ∧ (layerItemsA 13).length = 52 ∧
    layerItemsA 13 ≠ rep 16 (rnd 2 2) ++ rep 9 (rnd 3 2) ++ [.E 4, .G 3] := by decide

/-- Control of `layerItemsR` at `κ = 13`. Positive: it is the format's hosting layer `Lvm6.spongeLayerR 13`, of
`6 + 16 · 2 + 5 · 2 + 3 + 4 · 2 + 2 = 61` items. Negative: it is not a plain A-layer, and its position rounds 1-5
are not of degree 2. -/
theorem layerItemsR_ctl : layerItemsR 13 = Lvm6.spongeLayerR 13 ∧ (layerItemsR 13).length = 61 ∧
    layerItemsR 13 ≠ layerItemsA 13 ∧
    layerItemsR 13 ≠ rep 5 [.G 1] ++ [.G 1] ++ rep 16 (rnd 2 2) ++ rep 5 (rnd 2 2) ++ [.E 3, .G 2, .G 1] ++
      rep 4 (rnd 2 2) ++ [.E 2, .G 2] := by decide

theorem spItemsB_eq (h : ℕ) : spItemsB h =
    rep h [.G 1] ++ ([.G 4, .D 8] ++ (headCoreItemsB h ++ (rep 8 (rnd 2 2) ++ [.E 1]))) := by
  simp only [spItemsB, coreItemsB, List.append_assoc, List.cons_append, List.nil_append]

section FollowB

variable (L : List V.Lev)

theorem fq_layerTailA (h : ℕ) (w p pt : List E2) (hpt : pt.length = h + 3) (v : E2) :
    FollowsQ (fun c : KClaim E2 ↦ c.point.length = h + 3) (layerTailA w p pt v)
      (opsOf L [.E 2] ++ opsOf L [.G 2]) := by
  unfold layerTailA
  exact FollowsQ.bind (fq_e2Reads L 2) fun _ _ ↦ (fq_e2Sample L _ 2).bind_ret fun _ _ ↦ hpt

theorem fq_layerA (h step : ℕ) (cl : KClaim E2) (hpt : cl.point.length = h + 3) :
    FollowsQ (fun c : KClaim E2 ↦ c.point.length = h + 3) (layerA h step cl)
      (opsOf L (layerItemsA h)) := by
  rw [layerItemsA_eq]
  simp only [opsOf_append]
  unfold layerA
  refine FollowsQ.bind ((fq_pack L _ 2 cl.point _).congr (by rw [hpt])) fun vp hvp ↦ ?_
  refine FollowsQ.bind (fq_sumcheck L _ 2 3 (by norm_num) 9 _) fun lv _ ↦ ?_
  exact fq_layerTailA L h cl.weights lv.1 vp.2 (by simp [hvp, hpt]) lv.2

theorem fq_layerAP (h step : ℕ) (cl : KClaim E2) (hpt : cl.point.length = h + 3) :
    FollowsQ (fun o : KClaim E2 × List E2 ↦ o.1.point.length = h + 3 ∧ o.2.length = 9) (layerAP h step cl)
      (opsOf L (layerItemsA h)) := by
  rw [layerItemsA_eq]
  simp only [opsOf_append]
  unfold layerAP
  refine FollowsQ.bind ((fq_pack L _ 2 cl.point _).congr (by rw [hpt])) fun vp hvp ↦ ?_
  refine FollowsQ.bind (fq_sumcheck L _ 2 3 (by norm_num) 9 _) fun lv hlv ↦ ?_
  exact (fq_layerTailA L h cl.weights lv.1 vp.2 (by simp [hvp, hpt]) lv.2).bind_ret
    (Q := fun o : KClaim E2 × List E2 ↦ o.1.point.length = h + 3 ∧ o.2.length = 9) fun _ hc ↦ ⟨hc, hlv⟩

theorem fq_rideStart :
    FollowsQ (fun tm : List E2 × E2 ↦ tm.1.length = 5) rideStart (opsOf L (rep 5 [.G 1]) ++ opsOf L [.G 1]) := by
  unfold rideStart
  exact FollowsQ.bind (fq_e2Samples L _ 1 5) fun _ hτ ↦
    (fq_e2Sample L _ 1).bind_ret (Q := fun tm : List E2 × E2 ↦ tm.1.length = 5) fun _ _ ↦ hτ

theorem fq_rideTurn (τ : List E2) (μ : E2) (p : List E2) (v : E2) :
    FollowsQ (fun _ ↦ True) (rideTurn τ μ p v) (opsOf L [.E 3] ++ (opsOf L [.G 2] ++ opsOf L [.G 1])) := by
  unfold rideTurn
  exact FollowsQ.bind (fq_e2Reads L 3) fun _ _ ↦ FollowsQ.bind (fq_e2Sample L _ 2) fun _ _ ↦
    (fq_e2Sample L _ 1).bind_ret (Q := fun _ ↦ True) fun _ _ ↦ trivial

/-- The riders' lengths after `k` of the wiring's challenges, on every run. -/
abbrev RideLen (h k : ℕ) (o : KClaim E2 × RideSt) : Prop :=
  o.1.point.length = h + 3 ∧ o.2.rx.length = h + 3 + 5 ∧ o.2.ry.length = k

theorem fq_layerR (h step : ℕ) (cl : KClaim E2) (hpt : cl.point.length = h + 3) :
    FollowsQ (RideLen h 4) (layerR h step cl) (opsOf L (layerItemsR h)) := by
  rw [layerItemsR_eq]
  simp only [opsOf_append]
  unfold layerR
  refine FollowsQ.bind (fq_rideStart L) fun tm _ ↦ ?_
  refine FollowsQ.bind ((fq_pack L _ 2 cl.point _).congr (by rw [hpt])) fun vp hvp ↦ ?_
  refine FollowsQ.bind (fq_sumcheck L _ 2 4 (by norm_num) 5 _) fun l5 hl5 ↦ ?_
  refine FollowsQ.bind (fq_rideTurn L _ _ _ _) fun t _ ↦ ?_
  refine FollowsQ.bind (fq_sumcheck L _ 2 3 (by norm_num) 4 _) fun l4 hl4 ↦ ?_
  exact (fq_layerTailA L h cl.weights _ vp.2 (by simp [hvp, hpt]) l4.2).bind_ret
    (Q := RideLen h 4) fun _ hc ↦ ⟨hc, by simp [hvp, hpt, hl5], hl4⟩

theorem fq_layersR (h : ℕ) (cl : KClaim E2) (hpt : cl.point.length = h + 3) :
    FollowsQ (RideLen h 13) (layersR h cl)
      (opsOf L (layerItemsA h ++ (layerItemsR h ++ layerItemsA h))) := by
  unfold layersR
  rw [opsOf_append, opsOf_append]
  refine FollowsQ.bind (fq_layerA L h 0 cl hpt) fun c1 hc1 ↦ ?_
  refine FollowsQ.bind (fq_layerR L h 1 c1 hc1) fun cr hcr ↦ ?_
  exact (fq_layerAP L h 2 cr.1 hcr.1).bind_ret
    (Q := RideLen h 13) fun _ hc ↦ ⟨hc.1, hcr.2.1, by simp [hcr.2.2, hc.2]⟩

theorem fq_kHead6Multi (h : ℕ) (inst sl : List E2) (hi : inst.length = h) (hsl : sl.length = 9) :
    FollowsQ (fun hd : HeadOut × RideSt ↦ hd.1.claim.point.length = h + 3 ∧ hd.2.rx.length = h + 3 + 5 ∧
        hd.2.ry.length = 13) (kHead6Multi h inst sl)
      (opsOf L (headCoreItemsB h)) := by
  unfold kHead6Multi headCoreItemsB
  rw [opsOf_append]
  refine FollowsQ.bind (fq_e2Read.congr (ops_E L 1).symm) fun ctot _ ↦ ?_
  have hpt : (firstClaimB inst (sl.take 3) ((sl.drop 3).take 3) (sl.drop 6) [] ctot).point.length = h + 3 := by
    simp only [firstClaimB, List.length_append, List.length_take, hi, hsl]
    omega
  exact (fq_layersR L h _ hpt).bind_ret
    (Q := fun hd : HeadOut × RideSt ↦ hd.1.claim.point.length = h + 3 ∧ hd.2.rx.length = h + 3 + 5 ∧
      hd.2.ry.length = 13) fun c hc ↦ hc

/-- The typed riders' output lengths: the zerocheck's point and the wiring's point. -/
abbrev RideOutLen (n : ℕ) (o : RideOut) : Prop := o.rx.length = n ∧ o.ry.length = rideY

theorem fq_spongeEnd6Multi (h : ℕ) (claim : KClaim E2) (s : RideSt) {n : ℕ} (hrx : s.rx.length = n)
    (hry : s.ry.length = 13) :
    FollowsQ (fun en : EndOutB × RideOut ↦ RideOutLen n en.2) (spongeEnd6Multi h claim s)
      (opsOf L (rep 8 (rnd 2 2)) ++ opsOf L [.E 1]) := by
  unfold spongeEnd6Multi
  exact FollowsQ.bind (fq_sumcheck L _ 2 3 (by norm_num) 8 _) fun _ hlv ↦
    (fq_e2Read.congr (ops_E L 1).symm).bind_ret (Q := fun en : EndOutB × RideOut ↦ RideOutLen n en.2)
      fun _ _ ↦ ⟨hrx, by simp [hry, hlv]⟩

/-- Multi-segment sponge caller + core follows `spItemsB h`, and the riders' output has its lengths on every
run (`h + 3 + 5` coordinates of the zerocheck's point, `rideY` of the wiring's). -/
theorem fq_spCaller6Multi (h : ℕ) :
    FollowsQ (fun o : SpOutB × RideOut ↦ RideOutLen (h + 3 + 5) o.2) (spCaller6Multi h)
      (opsOf L (spItemsB h)) := by
  rw [spItemsB_eq]
  simp only [opsOf_append]
  unfold spCaller6Multi spongeCore6Multi
  refine FollowsQ.bind (fq_e2Samples L _ 1 h) fun r hr ↦ ?_
  refine FollowsQ.bind (fq_gPoint L _ 4 8) fun sl hsl ↦ ?_
  exact (FollowsQ.bind (Q := fun res : (HeadOut × EndOutB) × RideOut ↦ RideOutLen (h + 3 + 5) res.2)
    (fq_kHead6Multi L h r sl hr hsl) fun hd hhd ↦
    (fq_spongeEnd6Multi L _ _ _ hhd.2.1 hhd.2.2).bind_ret
      (Q := fun res : (HeadOut × EndOutB) × RideOut ↦ RideOutLen (h + 3 + 5) res.2) fun _ he ↦ he).bind_ret
    fun _ hres ↦ hres

/-- Multi-segment sponge caller + core follows `spItemsB h`. -/
theorem spCaller6Multi_follows (h : ℕ) (_hh : 4 ≤ h) :
    Follows (spCaller6Multi h) (opsOf L (spItemsB h)) := (fq_spCaller6Multi L h).follows

theorem allS_layerA (κ : ℕ) : AllS (layerItemsA κ) := by
  rw [layerItemsA_eq]
  exact allS_append (allS_rep (allS_rnd 2 2) _)
    (allS_append (allS_rep (allS_rnd 2 2) _) (by simp [AllS, simpleB]))

theorem allS_layerR (κ : ℕ) : AllS (layerItemsR κ) := by
  rw [layerItemsR_eq]
  exact allS_append (allS_append (allS_rep (by simp [AllS, simpleB]) _) (by simp [AllS, simpleB]))
    (allS_append (allS_rep (allS_rnd 2 2) _) (allS_append (allS_rep (allS_rnd 3 2) _)
      (allS_append (by simp [AllS, simpleB])
        (allS_append (allS_rep (allS_rnd 2 2) _) (by simp [AllS, simpleB])))))

theorem allS_headB (κ : ℕ) : AllS (headCoreItemsB κ) :=
  allS_append (by simp [AllS, simpleB])
    (allS_append (allS_layerA κ) (allS_append (allS_layerR κ) (allS_layerA κ)))

/-- Multi-segment sponge caller + core commits nothing. -/
theorem spCaller6Multi_noCommit (h : ℕ) (hh : 4 ≤ h) : Stmt.noCommit (spCaller6Multi h) := by
  refine nc_of_follows (spCaller6Multi_follows [] h hh) (ops_nocap [] _ ?_)
  rw [spItemsB_eq]
  exact allS_append (allS_rep (by simp [AllS, simpleB]) _)
    (allS_append (by simp [AllS, simpleB])
      (allS_append (allS_headB h) (allS_append (allS_rep (allS_rnd 2 2) _) (by simp [AllS, simpleB]))))

end FollowB

end Lvm6.KBB
