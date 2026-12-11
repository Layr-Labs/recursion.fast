-- Multi-segment (D = 3, S = 8, slotBits = 8) Keccak sponge batch (`spCaller6Multi`) in the doom calculus,
-- plus its schedule `Follows` and `Stmt.noCommit` proofs. Purely Shape-B-local twin of `Lvm6KSponge`.
import Lvm6KMultiHead
import Lvm6QKFollow

set_option autoImplicit false

namespace Lvm6.KB

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (stAt laneWord inState lane_inState laneWord_inState roundsFrom sbit)
open Lvm.E2V Lvm6.K Lvm6.KPack Lvm6.QK
open Lvm6 (Item rep rnd Op Follows opsOf opsOf_append)
open Lvm.ASM (εS)
open Finset
open scoped ENNReal

/-! ## The sponge input end (`4 + 8 = 12` plain rounds, `2^8` slots, 8 segments) -/

/-- Closed-form sponge input-end weight of slice `z` at slot point `ϱs` (slots `25*m + l`, `m < 8`). -/
def spWtB {F : Type} [Field F] (rseg w ϱs : List F) (z : ℕ) : F :=
  ∑ m ∈ range 8, eqAtF rseg m * ∑ l ∈ range 25, eqAtF ϱs (25 * m + l) * w.getD (64 * l + z) 0

section EndB

variable (P : ℕ)

theorem statesB_3 (col : ℕ → K) (m x : ℕ) {j : ℕ} (hj : j < 1600) :
    statesOfB (inState (P + 4) col) 3 m x j =
      (col (x + 2 ^ (P + 4) * (25 * m + j / 64))).toBitVec.getLsbD (j % 64) := by
  show sbit (inState (P + 4) col m x) j = _
  rw [sbit, lane_inState _ _ _ _ (by omega)]
  rfl

/-- Claim at depth 3 restricted to instance `i < 16`. -/
def PhiIFB (col : ℕ → K) (claim : KClaim E2) (i : ℕ) : E2 :=
  ∑ z ∈ range (2 ^ (P + 3)), eqAtF claim.point z *
    ∑ j ∈ range 1600, claim.weights.getD j 0 *
      bitF (stAt (statesOfB (inState (P + 4) col) 3) P z i j)

def PhiTFB (col : ℕ → K) (claim : KClaim E2) (pt : List E2) : E2 :=
  ∑ i ∈ range (2 ^ 4), eqAtF pt i * PhiIFB P col claim i

/-- The 4 instance rounds' family. -/
def FlFB (col : ℕ → K) (claim : KClaim E2) (acc : List E2) : E2 :=
  cubeSumF (fun pt ↦ MuTF claim.mu pt * PhiTFB P col claim pt) 4 acc

theorem FlFB_plain {β : Type} (qk : β → ℕ → K) (claim : KClaim E2) :
    PlainFamilyF (fun q acc ↦ FlFB P (qk q) claim acc) 2 4 :=
  cube_plainFamilyF (fun q pt ↦ MuTF claim.mu pt * PhiTFB P (qk q) claim pt) 4
    fun _ pre post ↦ polyLEF_mle_mul _ _ _ _ pre post

theorem FlFB_nil (col : ℕ → K) (claim : KClaim E2) :
    FlFB P col claim [] =
      claimSumB (statesOfB (inState (P + 4) col) 3) P claim.point claim.mu claim.weights := by
  rw [FlFB, cubeSumF_nil]
  have hu : ∀ u ∈ range (2 ^ 4), MuTF claim.mu (bitsF u 4) * PhiTFB P col claim (bitsF u 4) =
      claim.mu.getD u 0 * PhiIFB P col claim u := by
    intro u hu
    rw [MuTF, PhiTFB, sum_eqAtF_bitsF (Finset.mem_range.1 hu),
      sum_eqAtF_bitsF (Finset.mem_range.1 hu)]
  rw [Finset.sum_congr rfl hu, claimSumB]
  simp only [PhiIFB, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ by ring

/-- Slot weight for 8 segments (`0 ≤ o < 200`, `z < 64`). -/
def slotWtB (rseg w : List E2) (o z : ℕ) : E2 :=
  if o < 200 ∧ z < 64 then eqAtF rseg (o / 25) * w.getD (64 * (o % 25) + z) 0 else 0

/-- Slot weights extended over the 8 slot bits. -/
def WsFB (claim : KClaim E2) (z : ℕ) (pt : List E2) : E2 :=
  ∑ o ∈ range (2 ^ 8), eqAtF pt o * slotWtB (claim.point.drop P) claim.weights o z

/-- Slice `z` at `(low, pack)`, extended over the 8 slot bits. -/
def QsFB (col : ℕ → K) (a : List E2) (z : ℕ) (pt : List E2) : E2 :=
  ∑ o ∈ range (2 ^ 8), eqAtF pt o * sliceMleF P col a o z

/-- The 8 slot rounds' family at instance point `low`. -/
def FsFB (col : ℕ → K) (claim : KClaim E2) (low : List E2) (acc : List E2) : E2 :=
  cubeSumF (fun pt ↦ MuTF claim.mu low * ∑ z ∈ range 64,
    WsFB P claim z pt * QsFB P col (low ++ claim.point.take P) z pt) 8 acc

theorem FsFB_plain {β : Type} (qk : β → ℕ → K) (claim : KClaim E2) (low : List E2) :
    PlainFamilyF (fun q acc ↦ FsFB P (qk q) claim low acc) 2 8 :=
  cube_plainFamilyF (fun q pt ↦ MuTF claim.mu low * ∑ z ∈ range 64,
      WsFB P claim z pt * QsFB P (qk q) (low ++ claim.point.take P) z pt) 8
    fun _ pre post ↦ PolyLEF.const_mul (PolyLEF.sum _ fun _ _ ↦
      polyLEF_mle_mul _ _ _ _ pre post) _

theorem phi_eqFB (col : ℕ → K) (claim : KClaim E2) (hshape : ClaimShapeB P claim) {low : List E2}
    (hlow : low.length = 4) :
    PhiTFB P col claim low = ∑ o ∈ range (2 ^ 8), ∑ z ∈ range 64,
      slotWtB (claim.point.drop P) claim.weights o z *
        sliceMleF P col (low ++ claim.point.take P) o z := by
  have hb : (claim.point.take P).length = P := by simp [hshape.2.1]
  have hX : ∀ z i, ∑ j ∈ range 1600, claim.weights.getD j 0 *
      bitF (stAt (statesOfB (inState (P + 4) col) 3) P z i j) =
        GinF P col claim (z / 2 ^ P) (i + 16 * (z % 2 ^ P)) := fun z i ↦
    Finset.sum_congr rfl fun j hj ↦ by
      rw [stAt, statesB_3 P col _ _ (Finset.mem_range.1 hj)]
  have hphi : PhiTFB P col claim low = ∑ z ∈ range (2 ^ (P + 3)),
      eqAtF (claim.point.take P ++ claim.point.drop P) z *
        ∑ i ∈ range 16, eqAtF low i * GinF P col claim (z / 2 ^ P) (i + 16 * (z % 2 ^ P)) := by
    rw [List.take_append_drop, PhiTFB]
    simp only [PhiIFB, hX]
    rw [show (2 : ℕ) ^ 4 = 16 from rfl]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hphi, sum_splitB hlow hb (GinF P col claim)]
  rw [show 2 ^ 8 = 8 * 25 + 56 from rfl, Finset.sum_range_add, sum_range_mulK 8 25]
  have hzero : ∑ x ∈ range 56, ∑ z ∈ range 64,
      slotWtB (claim.point.drop P) claim.weights (8 * 25 + x) z *
        sliceMleF P col (low ++ claim.point.take P) (8 * 25 + x) z = 0 :=
    Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun z _ ↦ by
      rw [slotWtB, ite_eq_right (by omega), zero_mul]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm' := Finset.mem_range.1 hm
  simp only [GinF_eq, sliceMleF, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z hz ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  have hl' := Finset.mem_range.1 hl
  have hz' := Finset.mem_range.1 hz
  rw [slotWtB, ite_eq_left (show 25 * m + l < 200 ∧ z < 64 by omega),
    show (25 * m + l) / 25 = m by omega, show (25 * m + l) % 25 = l by omega]
  ring

theorem FsFB_nil (col : ℕ → K) (claim : KClaim E2) (hshape : ClaimShapeB P claim) {low : List E2}
    (hlow : low.length = 4) :
    FsFB P col claim low [] = MuTF claim.mu low * PhiTFB P col claim low := by
  rw [FsFB, cubeSumF_nil, ← Finset.mul_sum, phi_eqFB P col claim hshape hlow]
  refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun z _ ↦ ?_)
  rw [WsFB, QsFB, sum_eqAtF_bitsF (Finset.mem_range.1 hu), sum_eqAtF_bitsF (Finset.mem_range.1 hu)]

/-- The 12-round sponge input-end family (4 instance rounds + 8 slot rounds). -/
def FeSpB (col : ℕ → K) (claim : KClaim E2) (acc : List E2) : E2 :=
  if acc.length ≤ 4 then FlFB P col claim acc else FsFB P col claim (acc.take 4) (acc.drop 4)

theorem FeSpB_nil (col : ℕ → K) (claim : KClaim E2) : FeSpB P col claim [] = FlFB P col claim [] := by
  rw [FeSpB, ite_eq_left (by simp)]

theorem FeSpB_plain {β : Type} (qk : β → ℕ → K) (claim : KClaim E2) (hshape : ClaimShapeB P claim) :
    PlainFamilyF (fun q acc ↦ FeSpB P (qk q) claim acc) 2 12 := by
  intro q acc hacc
  beta_reduce
  by_cases h4 : acc.length < 4
  · obtain ⟨h1, h2⟩ := FlFB_plain P qk claim q acc h4
    beta_reduce at h1 h2
    have e : ∀ x, FeSpB P (qk q) claim (acc ++ [x]) = FlFB P (qk q) claim (acc ++ [x]) := fun x ↦ by
      rw [FeSpB, ite_eq_left (by simp; omega)]
    refine ⟨h1.congr fun x ↦ (e x).symm, ?_⟩
    rw [e, e, FeSpB, ite_eq_left (by omega)]
    exact h2
  · have ht : ∀ x : E2, (acc ++ [x]).take 4 = acc.take 4 := fun x ↦
      List.take_append_of_le_length (by omega)
    have hd : ∀ x : E2, (acc ++ [x]).drop 4 = acc.drop 4 ++ [x] := fun x ↦
      List.drop_append_of_le_length (by omega)
    have e : ∀ x, FeSpB P (qk q) claim (acc ++ [x]) =
        FsFB P (qk q) claim (acc.take 4) (acc.drop 4 ++ [x]) := fun x ↦ by
      rw [FeSpB, ite_eq_right (by simp; omega), ht, hd]
    obtain ⟨h1, h2⟩ := FsFB_plain P qk claim (acc.take 4) q (acc.drop 4) (by simp; omega)
    beta_reduce at h1 h2
    refine ⟨h1.congr fun x ↦ (e x).symm, ?_⟩
    rw [e, e, ← h2]
    by_cases h5 : acc.length = 4
    · rw [FeSpB, ite_eq_left (by omega), FlFB, cubeSumF_full _ h5, List.take_of_length_le (by omega),
        List.drop_eq_nil_of_le (by omega), FsFB_nil P (qk q) claim hshape h5]
    · rw [FeSpB, ite_eq_right (by omega)]

theorem spWtB_eq (claim : KClaim E2) (slot : List E2) {z : ℕ} (hz : z < 64) :
    spWtB (claim.point.drop P) claim.weights slot z = WsFB P claim z slot := by
  rw [WsFB, show 2 ^ 8 = 8 * 25 + 56 from rfl, Finset.sum_range_add, sum_range_mulK 8 25]
  have hzero : ∑ x ∈ range 56, eqAtF slot (8 * 25 + x) *
      slotWtB (claim.point.drop P) claim.weights (8 * 25 + x) z = 0 :=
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

theorem slices_eqFB (col : ℕ → K) {a slot : List E2} (ha : a.length = P + 4) (hslot : slot.length = 8)
    (z : ℕ) :
    ∑ n ∈ range (2 ^ (P + 4 + 8)), eqAtF (a ++ slot) n * bitF ((col n).toBitVec.getLsbD z) =
      QsFB P col a z slot := by
  rw [← hslot, col_splitF ha, QsFB, hslot]
  rfl

theorem final_spFB (col : ℕ → K) (claim : KClaim E2) (hshape : ClaimShapeB P claim)
    {lv slices : List E2} (hlv : lv.length = 12) (value : E2)
    (hs : SlicesTrue6 (P + 4 + 8) col (lv.take 4 ++ claim.point.take P ++ lv.drop 4) slices)
    (hc : multilinearEvalF claim.mu (lv.take 4) *
      ∑ z ∈ range 64, spWtB (claim.point.drop P) claim.weights (lv.drop 4) z * slices.getD z 0 =
        value) :
    value = FeSpB P col claim lv := by
  have hlow : (lv.take 4).length = 4 := by simp [hlv]
  have hslot : (lv.drop 4).length = 8 := by simp [hlv]
  have ha : (lv.take 4 ++ claim.point.take P).length = P + 4 := by
    simp [hlv, hshape.2.1]; omega
  rw [FeSpB, ite_eq_right (by omega), FsFB, cubeSumF_full _ hslot, ← hc, multilinearEvalF_mu hshape.1 hlow]
  refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun z hz ↦ ?_)
  have hz' := Finset.mem_range.1 hz
  rw [spWtB_eq P claim _ hz', hs.2.2 z hz', slices_eqFB P col ha hslot z]

end EndB

/-! ## The multi-segment sponge programs -/

/-- Multi-segment sponge input end (`4 + 8 = 12` plain rounds, 64 slices). -/
def spongeEnd6Multi (P : ℕ) (claim : KClaim E2) : VerifierProgram EndOut :=
  sumcheckE2 gC2 claim.value 3 (List.replicate 12 none) >>= fun lv ↦
  e2Reads 64 >>= fun s ↦
  VerifierProgram.require (multilinearEvalF claim.mu (lv.1.take 4) *
    ∑ z ∈ range 64, spWtB (claim.point.drop P) claim.weights (lv.1.drop 4) z * s.getD z 0 =
      lv.2) >>= fun _ ↦
  pure ⟨lv.1, lv.1.take 4 ++ claim.point.take P ++ lv.1.drop 4, s⟩

/-- Multi-segment sponge core (`D = 3, S = 8`). -/
def spongeCore6Multi (P : ℕ) (inst output : List E2) : VerifierProgram (HeadOut × EndOut) :=
  kHead6Multi P inst output >>= fun hd ↦ spongeEnd6Multi P hd.claim >>= fun en ↦ pure (hd, en)

/-- Multi-segment sponge caller (`h` instance coords, 25 scalars, `D = 3, S = 8` core). -/
def spCaller6Multi (h : ℕ) : VerifierProgram SpOut :=
  e2Samples gC1 h >>= fun r ↦
  e2Reads 25 >>= fun v ↦
  spongeCore6Multi (h - 4) r v >>= fun res ↦
  pure (r, v, res)

theorem spCaller6Multi_eq (P : ℕ) :
    spCaller6Multi (P + 4) = (e2Samples gC1 (P + 3 + 1) >>= fun r ↦ e2Reads (24 + 1) >>= fun v ↦
      spongeCore6Multi P r v >>= fun res ↦ pure (r, v, res)) := by
  rw [spCaller6Multi, Nat.add_sub_cancel]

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
def SpongeClaimsB (h nt : ℕ) (sp : ℕ → K) (Y : ℕ → ℕ → K) (out : SpOut) : Prop :=
  ColTrue (h + 8) sp (out.1 ++ out.2.2.1.ϱm, out.2.2.1.cout) ∧
    SlicesTrue6 (h + 8) sp out.2.2.2.pt out.2.2.2.s ∧
    ∀ l < nt, stepMleK h out.1 (Y l) = out.2.1.getD l 0

/-- Lengths of `spCaller6Multi h`'s output. -/
def SpongeShapeB (h : ℕ) (out : SpOut) : Prop :=
  out.1.length = h ∧ out.2.1.length = 25 ∧ out.2.2.1.sl.length = 8 ∧
    ClaimShapeB (h - 4) out.2.2.1.claim ∧ out.2.2.1.ϱm.length = 8 ∧ out.2.2.2.ϱ.length = 12 ∧
    out.2.2.2.pt.length = h + 8 ∧ out.2.2.2.s.length = 64

variable {β : Type} {C : List Ev → Set β} [Finite β]

open Classical in
noncomputable def endSpecMulti (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (qk : β → ℕ → K) (P : ℕ) (claim : KClaim E2) (hshape : ClaimShapeB P claim) {T : ℝ≥0∞}
    (hT : T ≤ εS) :
    Spec (spongeEnd6Multi P claim)
      (Doomed C (fun q ↦ ClaimTrueB (statesOfB (inState (P + 4) (qk q)) 3) P claim ∧ R q))
      (fun en h ↦ en.ϱ.length = 12 ∧ en.pt.length = P + 4 + 8 ∧ en.s.length = 64 ∧
        Doomed C (fun q ↦ SlicesTrue6 (P + 4 + 8) (qk q) en.pt en.s ∧ R q) h) εS 0 T :=
  ((sumcheckGSpec (T := 0) hst hcard R (FeSpB_plain P qk claim hshape) (count := 3) (by norm_num)
      (by norm_num) (g := gC2) (by norm_num) errG_c2 12 [] claim.value (by simp)).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv, hR⟩ ↦
      ⟨by rw [ClaimTrueB, ← FlFB_nil, ← FeSpB_nil]; exact hv, hR⟩)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun lv ↦
  if hy : lv.1.length = 12 then
    ((e2ReadsSpec (T := T) hst _ hT 63).mono (fun _ hd ↦ hd.2) (fun _ _ h' ↦ h') le_rfl le_rfl
      le_rfl).bind' fun s ↦
    (Spec.require
      (Pre := fun h ↦ s.length = 63 + 1 ∧
        Doomed C (fun q ↦ lv.2 = FeSpB P (qk q) claim ([] ++ lv.1) ∧ R q) h)
      (Post := fun _ h ↦ s.length = 63 + 1 ∧ Doomed C (fun q ↦
        SlicesTrue6 (P + 4 + 8) (qk q) (lv.1.take 4 ++ claim.point.take P ++ lv.1.drop 4) s ∧
          R q) h)
      fun _ hd hc ↦ ⟨hd.1, Doomed.mono hd.2 fun q ⟨hs, hR⟩ ↦ ⟨by
        rw [List.nil_append]
        exact final_spFB P (qk q) claim hshape hy _ hs hc, hR⟩⟩).bind' fun _ ↦
    (Spec.ret (⟨lv.1, lv.1.take 4 ++ claim.point.take P ++ lv.1.drop 4, s⟩ : EndOut)).mono
      (fun _ hd ↦ ⟨hy, by simp [hy, hshape.2.1]; omega, hd.1, hd.2⟩)
      (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hy hd.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl

abbrev CorePostB (P : ℕ) (sp : β → ℕ → K) (R : β → Prop) (r : List E2) (res : HeadOut × EndOut)
    (hist : List Ev) : Prop :=
  res.1.sl.length = 8 ∧ ClaimShapeB P res.1.claim ∧ res.1.ϱm.length = 8 ∧ res.2.ϱ.length = 12 ∧
    res.2.pt.length = P + 4 + 8 ∧ res.2.s.length = 64 ∧
    Doomed C (fun q ↦ ColTrue (P + 4 + 8) (sp q) (r ++ res.1.ϱm, res.1.cout) ∧
      SlicesTrue6 (P + 4 + 8) (sp q) res.2.pt res.2.s ∧ R q) hist

open Classical in
noncomputable def coreSpecMulti (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (sp : β → ℕ → K) (P : ℕ) {r v : List E2} (hr : r.length = P + 4) (hv : v.length = 25)
    {T : ℝ≥0∞} (hT : T ≤ εS) :
    Spec (spongeCore6Multi P r v)
      (Doomed C (fun q ↦ outClaimsTrueMidB (P + 4) (inState (P + 4) (sp q)) r v ∧
        midAgreeB (P + 4) (inState (P + 4) (sp q)) r ∧ R q))
      (CorePostB (C := C) P sp R r) εS 0 T :=
  (headSpecMulti (T := 0) hst hcard R (fun q ↦ inState (P + 4) (sp q)) sp P
      (fun q m _ x l hl ↦ by
        show laneWord (inState (P + 4) (sp q) (m + 1) x) l = _
        exact laneWord_inState (P + 4) (sp q) (m + 1) x hl)
      hr hv zero_le).bind' fun hd ↦
  if hh : hd.sl.length = 8 ∧ ClaimShapeB P hd.claim ∧ hd.ϱm.length = 8 then
    ((endSpecMulti (T := T) hst hcard
        (fun q ↦ stepMleK (P + 4 + 8) (r ++ hd.ϱm) (sp q) = hd.cout ∧ R q) sp P hd.claim hh.2.1
        hT).mono
      (fun _ hp ↦ hp.2.2.2) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun en ↦
    (Spec.ret (hd, en)).mono
      (fun _ hp ↦ ⟨hh.1, hh.2.1, hh.2.2, hp.1, hp.2.1, hp.2.2.1,
        Doomed.mono hp.2.2.2 fun q ⟨hcol, hs, hR⟩ ↦ ⟨hs, hcol.2, hR⟩⟩)
      (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hh ⟨hp.1, hp.2.1, hp.2.2.1⟩) (fun _ _ h' ↦ h') le_rfl le_rfl
    le_rfl

abbrev SpPostB (h nt : ℕ) (sp : β → ℕ → K) (Y : β → ℕ → ℕ → K) (R : β → Prop) (out : SpOut)
    (hist : List Ev) : Prop :=
  SpongeShapeB h out ∧ Doomed C (fun q ↦ SpongeClaimsB h nt (sp q) (Y q) out ∧ R q) hist

open Classical in
noncomputable def spongeSpecMultiW (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (P nt : ℕ)
    (hnt : nt ≤ 25) (sp : β → ℕ → K) (Y : β → ℕ → ℕ → K) (R : β → Prop) {T : ℝ≥0∞}
    (hT : T ≤ εS) :
    Spec (spCaller6Multi (P + 4))
      (Doomed C (fun q ↦ RegionValidB (P + 4) (sp q) ∧ Lvm.KG.OutRel (P + 4) nt (sp q) (Y q) ∧ R q))
      (SpPostB (C := C) (P + 4) nt sp Y R) εS 0 T :=
  Spec.congr (spCaller6Multi_eq P).symm <|
  ((zeroSpecE2 (T := 0) hst hcard (g := gC1) (by norm_num)
      (fun q ↦ callDeltaB (P + 4) nt (sp q) (Y q)) R (n := P + 4 + 8) (m := P + 3) (by omega)
      errG_c1).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hz, hR⟩ ↦
      ⟨(valid_of_callDeltaB_zero (P + 4) nt (sp q) (Y q) hnt hz).1,
        (valid_of_callDeltaB_zero (P + 4) nt (sp q) (Y q) hnt hz).2, hR⟩)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun r ↦
  if hr : r.length = P + 4 then
    ((e2ReadsSpec (T := 0) hst
        (fun q ↦ ZeroOnF (callDeltaB (P + 4) nt (sp q) (Y q)) r (P + 4 + 8) ∧ R q) zero_le 24).mono
      (fun _ hd ↦ hd.2) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun v ↦
    if hv : v.length = 25 then
      ((coreSpecMulti (T := T) hst hcard
          (fun q ↦ (∀ l < nt, stepMleK (P + 4) r (Y q l) = v.getD l 0) ∧ R q) sp P hr hv hT).mono
        (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hout, hmid, htied, hR⟩ ↦
          ⟨callDeltaB_zeroOn (P + 4) nt (sp q) (Y q) hr hnt hout hmid htied, hR⟩)
        (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun res ↦
      (Spec.ret (r, v, res)).mono
        (fun _ hp ↦ ⟨⟨hr, hv, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1⟩,
          Doomed.mono hp.2.2.2.2.2.2 fun q ⟨⟨hcol, hs, htied⟩, hR⟩ ↦ ⟨hcol, hs, htied, hR⟩⟩)
        (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hd ↦ hv hd.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hr hd.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl

/-- Multi-segment sponge caller spec (`h ≥ 5, nt ≤ 25`). -/
theorem spongeSpecMulti (h nt : ℕ) (hh : 5 ≤ h) (hnt : nt ≤ 25)
    {β : Type} [Finite β] (C : List Ev → Set β) (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1)
    (sp : β → ℕ → K) (Y : β → ℕ → ℕ → K) (R : β → Prop) (T : ℝ≥0∞) (hT : T ≤ εS) :
    Nonempty (Spec (spCaller6Multi h)
      (Doomed C (fun q ↦ RegionValidB h (sp q) ∧ Lvm.KG.OutRel h nt (sp q) (Y q) ∧ R q))
      (SpPostB (C := C) h nt sp Y R) εS 0 T) := by
  obtain ⟨P, rfl⟩ : ∃ P, h = P + 4 := ⟨h - 4, by omega⟩
  exact ⟨spongeSpecMultiW hst hcard P nt hnt sp Y R hT⟩

/-! ## Schedule `Follows` and `Stmt.noCommit` -/

/-- One multi-segment layer's items (`κ - 1` pack+segment rounds = `P + 3`). -/
def layerItemsB (κ : ℕ) : List Item :=
  [.E 47, .G 6] ++ rep (κ - 1) (rnd 2 2) ++ rep 11 (rnd 3 2) ++ [.E 3, .G 2]

/-- Multi-segment head items: `G(4) D(7)`, `c_st`, 3 layers, 8 slot rounds, `c_out`. -/
def headCoreItemsB (κ : ℕ) : List Item :=
  [.G 4, .D 7] ++ ([.E 1] ++ (rep 3 (layerItemsB κ) ++ (rep 8 (rnd 2 2) ++ [.E 1])))

/-- Multi-segment sponge core items: head + 12 input rounds + 64 slices. -/
def coreItemsB (κ : ℕ) : List Item :=
  headCoreItemsB κ ++ rep 12 (rnd 2 2) ++ [.E 64]

/-- Multi-segment sponge caller + core items (`h` instance coords + 25 outputs + core). -/
def spItemsB (h : ℕ) : List Item :=
  rep h [.G 1] ++ [.E 25] ++ coreItemsB h

theorem layerItemsB_eq (κ : ℕ) : layerItemsB κ =
    [.E 47] ++ ([.G 6] ++ (rep (κ - 1) (rnd 2 2) ++ (rep 11 (rnd 3 2) ++ ([.E 3] ++ [.G 2])))) := by
  simp only [layerItemsB, List.append_assoc, List.cons_append, List.nil_append]

theorem spItemsB_eq (h : ℕ) : spItemsB h =
    rep h [.G 1] ++ ([.E 25] ++ (headCoreItemsB h ++ (rep 12 (rnd 2 2) ++ [.E 64]))) := by
  simp only [spItemsB, coreItemsB, headCoreItemsB, List.append_assoc, List.cons_append, List.nil_append]

section FollowB

variable (L : List V.Lev)

theorem fq_layer6Multi (P step : ℕ) (cl : KClaim E2) (hpt : cl.point.length = P + 3) :
    FollowsQ (fun c : KClaim E2 ↦ c.point.length = P + 3) (layer6Multi P step cl)
      (opsOf L (layerItemsB (P + 4))) := by
  rw [layerItemsB_eq, show P + 4 - 1 = P + 3 by omega]
  simp only [opsOf_append]
  unfold layer6Multi layerTailE2N
  refine FollowsQ.bind (fq_e2Reads L 47) fun _ _ ↦ FollowsQ.bind (o₁ := []) (fq_require _) fun _ _ ↦
    FollowsQ.bind (fq_e2Sample L _ 6) fun _ _ ↦ ?_
  refine FollowsQ.bind ((fq_pack L _ 2 cl.point _).congr (by rw [hpt])) fun vp hvp ↦ ?_
  refine FollowsQ.bind (fq_sumcheck L _ 2 4 (by norm_num) 11 _) fun _ _ ↦ ?_
  exact FollowsQ.bind (fq_e2Reads L 3) fun _ _ ↦ FollowsQ.bind (o₁ := []) (fq_require _) fun _ _ ↦
    (fq_e2Sample L _ 2).bind_ret fun _ _ ↦ by simp only [hvp, hpt]

theorem fq_layers6Multi (P : ℕ) : ∀ (steps : List ℕ) (cl : KClaim E2), cl.point.length = P + 3 →
    FollowsQ (fun c : KClaim E2 ↦ c.point.length = P + 3) (layers6Multi P steps cl)
      (opsOf L (rep steps.length (layerItemsB (P + 4))))
  | [], _, hpt => ⟨rfl, hpt⟩
  | s :: steps, cl, hpt => by
    rw [List.length_cons, show rep (steps.length + 1) (layerItemsB (P + 4)) =
      layerItemsB (P + 4) ++ rep steps.length (layerItemsB (P + 4)) from rfl, opsOf_append]
    exact FollowsQ.bind (fq_layer6Multi L P s cl hpt) fun c hc ↦ fq_layers6Multi P steps c hc

theorem fq_kHead6Multi (P : ℕ) (inst output : List E2) (hi : inst.length = P + 4) :
    FollowsQ (fun hd : HeadOut ↦ hd.claim.point.length = P + 3) (kHead6Multi P inst output)
      (opsOf L (headCoreItemsB (P + 4))) := by
  unfold kHead6Multi headCoreItemsB
  simp only [opsOf_append]
  refine FollowsQ.bind (fq_gPoint L _ 4 7) fun sl hsl ↦ FollowsQ.bind (fq_e2Read.congr (ops_E L 1).symm)
    fun cst _ ↦ ?_
  have hpt : (firstClaimB inst (sl.take 3) (sl.drop 3) output cst).point.length = P + 3 := by
    simp only [firstClaimB, List.length_append, List.length_drop, List.length_take, hi, hsl]
    omega
  refine FollowsQ.bind ((fq_layers6Multi L P (List.range 3) _ hpt).congr (by rw [List.length_range]))
    fun c hc ↦ ?_
  exact FollowsQ.bind (fq_sumcheck L _ 2 3 (by norm_num) 8 _) fun _ _ ↦
    (fq_e2Read.congr (ops_E L 1).symm).bind_nil fun _ _ ↦ fq_req_ret _ hc

theorem fq_spongeEnd6Multi (P : ℕ) (claim : KClaim E2) :
    FollowsQ (fun _ ↦ True) (spongeEnd6Multi P claim) (opsOf L (rep 12 (rnd 2 2)) ++ opsOf L [.E 64]) := by
  unfold spongeEnd6Multi
  exact FollowsQ.bind (fq_sumcheck L _ 2 3 (by norm_num) 12 _) fun _ _ ↦
    (fq_e2Reads L 64).bind_nil fun _ _ ↦ fq_req_ret _ trivial

/-- Multi-segment sponge caller + core follows `spItemsB h`. -/
theorem spCaller6Multi_follows (h : ℕ) (hh : 4 ≤ h) :
    Follows (spCaller6Multi h) (opsOf L (spItemsB h)) := by
  refine FollowsQ.follows (Q := fun _ ↦ True) ?_
  rw [spItemsB_eq]
  simp only [opsOf_append]
  unfold spCaller6Multi spongeCore6Multi
  refine FollowsQ.bind (fq_e2Samples L _ 1 h) fun r hr ↦ FollowsQ.bind (fq_e2Reads L 25) fun _ _ ↦ ?_
  rw [show headCoreItemsB h = headCoreItemsB (h - 4 + 4) by rw [Nat.sub_add_cancel hh]]
  exact (FollowsQ.bind (Q := fun _ ↦ True) (fq_kHead6Multi L (h - 4) r _ (by omega)) fun _ _ ↦
    (fq_spongeEnd6Multi L _ _).bind_ret (Q := fun _ ↦ True) fun _ _ ↦ trivial).bind_ret fun _ _ ↦ trivial

theorem allS_layerB (κ : ℕ) : AllS (layerItemsB κ) := by
  rw [layerItemsB_eq]
  exact allS_append (by simp [AllS, simpleB]) (allS_append (by simp [AllS, simpleB])
    (allS_append (allS_rep (allS_rnd 2 2) _)
      (allS_append (allS_rep (allS_rnd 3 2) _) (by simp [AllS, simpleB]))))

theorem allS_headB (κ : ℕ) : AllS (headCoreItemsB κ) :=
  allS_append (by simp [AllS, simpleB]) (allS_append (by simp [AllS, simpleB])
    (allS_append (allS_rep (allS_layerB κ) _) (allS_append (allS_rep (allS_rnd 2 2) _)
      (by simp [AllS, simpleB]))))

/-- Multi-segment sponge caller + core commits nothing. -/
theorem spCaller6Multi_noCommit (h : ℕ) (hh : 4 ≤ h) : Stmt.noCommit (spCaller6Multi h) := by
  refine nc_of_follows (spCaller6Multi_follows [] h hh) (ops_nocap [] _ ?_)
  rw [spItemsB_eq]
  exact allS_append (allS_rep (by simp [AllS, simpleB]) _)
    (allS_append (by simp [AllS, simpleB])
      (allS_append (allS_headB h) (allS_append (allS_rep (allS_rnd 2 2) _)
        (by simp [AllS, simpleB]))))

end FollowB

end Lvm6.KB
