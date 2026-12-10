-- New for lvm6 shallow sponge GKR (G4): the sponge batch with `2^k` segments: the input end over
-- `2^sb` slots (`spongeEndK`), the core, season 1's caller with a `2^sb`-table zero test
-- (`spCallerK`), statement `SpongeSpecStmtK`.
import Lvm6KHeadG

/-!
# The sponge batch with `2^k` segments

`Lvm6KSponge` with `2^k` segments of `d` rounds (`SegShape`) and `2^sb` slots, `25·2^k ≤ 2^sb`:
segment `s`'s input is committed on slots `25s … 25s + 24` of the sponge table.

* the input end's `4 + sb` plain rounds as one family `FeK` (the instance rounds `FlK`, then the
  slot rounds `FsK`): `FlK_nil`, `phi_eqK`, `FsK_nil`, `FeK_plain`; the weight in closed form
  `spWtK` (`spWtK_eq`), `slices_eqK`, `final_spK`;
* `endSpecK` (`spongeEndK`), `coreSpecK` (`spongeCoreK`);
* the caller's zero test `callDeltaK` (`25(2^k - 1) + nt` tables over `h + sb` variables):
  `valid_of_callDeltaK_zero` (`RegionValidK` and `OutRel`, through `keccakF1600 = roundsFrom 0 24`),
  `callDeltaK_zeroOn`, `inState_of_regionValidK`;
* `spongeSpecWK`, **`spongeSpecK`**: `SpongeSpecStmtK g sb h nt` for `4 ≤ h`, `nt ≤ 25`;
* `spCallerK_v1`, `spongeSpec6_of_K`: at `SegShape.v1` and six slot bits the program is
  `spCaller6` and the generic theorem gives the frozen `SpongeSpecStmt`; `spongeSpec_d6`,
  `spongeSpec_d3` at 6 × 4 (seven slot bits) and 3 × 8 (eight).
-/

set_option autoImplicit false

namespace Lvm6.KG

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (States Shape stAt sbit laneWord segStateS inState roundsFrom
  lane_inState keccakF_eq RegionValid)
open Lvm.E2V Lvm6.KPack Lvm6.K
open Lvm.ASM (εS)
open Finset
open scoped ENNReal

/-! ## Programs -/

/-- The segment coordinates `point[P] … point[P + k - 1]` of a claim's point. -/
def segPtK (g : SegShape) (P : ℕ) (point : List E2) : List E2 :=
  (List.range g.k).map fun i ↦ point.getD (P + i) 0

/-- **The sponge input end's weight** of slice `z` at the slot point `ϱs` (slots `25m + ℓ`):
`Σ_{m < 2^k} eq(r'_seg, m)·Σ_ℓ eq(ϱs, 25m + ℓ)·w_{64ℓ+z}`. -/
def spWtK (g : SegShape) (rseg w ϱs : List E2) (z : ℕ) : E2 :=
  ∑ m ∈ range (2 ^ g.k), eqAtF rseg m *
    ∑ l ∈ range 25, eqAtF ϱs (25 * m + l) * w.getD (64 * l + z) 0

/-- **The sponge's input end** with `2^k` segments: `4 + sb` plain rounds (4 low bits, `sb` slot
bits), 64 slices, the final check over slots `25m + ℓ`. -/
def spongeEndK (g : SegShape) (sb P : ℕ) (claim : KClaim E2) : VerifierProgram EndOut :=
  sumcheckE2 gC2 claim.value 3 (List.replicate (4 + sb) none) >>= fun lv ↦
  e2Reads 64 >>= fun s ↦
  VerifierProgram.require (multilinearEvalF claim.mu (lv.1.take 4) *
    ∑ z ∈ range 64, spWtK g (segPtK g P claim.point) claim.weights (lv.1.drop 4) z * s.getD z 0 =
      lv.2) >>= fun _ ↦
  pure ⟨lv.1, lv.1.take 4 ++ claim.point.take P ++ lv.1.drop 4, s⟩

/-- **The sponge core** with `2^k` segments: the head, then the input end. -/
def spongeCoreK (g : SegShape) (sb P : ℕ) (inst output : List E2) :
    VerifierProgram (HeadOut × EndOut) :=
  kHeadK g sb P inst output >>= fun hd ↦ spongeEndK g sb P hd.claim >>= fun en ↦ pure (hd, en)

/-- **The sponge caller** with `2^k` segments: `h` instance coordinates (`G(1)` each), 25 scalars,
the core. -/
def spCallerK (g : SegShape) (sb h : ℕ) : VerifierProgram SpOut :=
  e2Samples gC1 h >>= fun r ↦
  e2Reads 25 >>= fun v ↦
  spongeCoreK g sb (h - 4) r v >>= fun res ↦
  pure (r, v, res)

/-! ## The input end's algebra -/

theorem SegShape.one_le_sb (g : SegShape) {sb : ℕ} (hsb : 25 * 2 ^ g.k ≤ 2 ^ sb) : 1 ≤ sb := by
  rcases Nat.eq_zero_or_pos sb with h | h
  · rw [h, pow_zero] at hsb; have := g.one_le_pow; omega
  · exact h

/-- The claim at the states `st` (read with `P'` pack bits) restricted to instance `i`. -/
def PhiIK (st : States) (P' : ℕ) (claim : KClaim E2) (i : ℕ) : E2 :=
  ∑ z ∈ range (2 ^ (P' + 1)), eqAtF claim.point z *
    ∑ j ∈ range 1600, claim.weights.getD j 0 * bitF (stAt st P' z i j)

/-- `PhiIK`, extended over the four instance bits. -/
def PhiTK (st : States) (P' : ℕ) (claim : KClaim E2) (pt : List E2) : E2 :=
  ∑ i ∈ range (2 ^ 4), eqAtF pt i * PhiIK st P' claim i

/-- The instance rounds' family. -/
def FlK (st : States) (P' : ℕ) (claim : KClaim E2) (acc : List E2) : E2 :=
  cubeSumF (fun pt ↦ MuTF claim.mu pt * PhiTK st P' claim pt) 4 acc

theorem FlK_plain {β : Type} (st : β → States) (P' : ℕ) (claim : KClaim E2) :
    PlainFamilyF (fun q acc ↦ FlK (st q) P' claim acc) 2 4 :=
  cube_plainFamilyF (fun q pt ↦ MuTF claim.mu pt * PhiTK (st q) P' claim pt) 4
    fun _ pre post ↦ polyLEF_mle_mul _ _ _ _ pre post

theorem FlK_nil (st : States) (P' : ℕ) (claim : KClaim E2) :
    FlK st P' claim [] = claimSumF st P' claim.point claim.mu claim.weights := by
  rw [FlK, cubeSumF_nil]
  have hu : ∀ u ∈ range (2 ^ 4), MuTF claim.mu (bitsF u 4) * PhiTK st P' claim (bitsF u 4) =
      claim.mu.getD u 0 * PhiIK st P' claim u := by
    intro u hu
    rw [MuTF, PhiTK, sum_eqAtF_bitsF (Finset.mem_range.1 hu),
      sum_eqAtF_bitsF (Finset.mem_range.1 hu)]
  rw [Finset.sum_congr rfl hu, claimSumF]
  simp only [PhiIK, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ by ring

section End

variable (g : SegShape) (sb P : ℕ)

/-- The slot weight of slot `o`, slice `z`, at the inputs: segment `s`'s lane `ℓ` sits on slot
`25s + ℓ`, weighted `eq(seg, s)·w_{64ℓ+z}`. -/
def slotWtK (seg w : List E2) (o z : ℕ) : E2 :=
  ∑ s ∈ range (2 ^ g.k), eqAtF seg s *
    ∑ l ∈ range 25, if o = 25 * s + l then w.getD (64 * l + z) 0 else 0

/-- The slot weights of the claim at the inputs, slice `z`, extended over the `sb` slot bits. -/
def WsK (claim : KClaim E2) (z : ℕ) (pt : List E2) : E2 :=
  ∑ o ∈ range (2 ^ sb), eqAtF pt o * slotWtK g (claim.point.drop P) claim.weights o z

/-- Slice `z` at `(λ, r_pack)`, extended over the `sb` slot bits. -/
def QsK (col : ℕ → K) (a : List E2) (z : ℕ) (pt : List E2) : E2 :=
  ∑ o ∈ range (2 ^ sb), eqAtF pt o * sliceMleF P col a o z

/-- The slot rounds' family at the instance point `low`. -/
def FsK (col : ℕ → K) (claim : KClaim E2) (low acc : List E2) : E2 :=
  cubeSumF (fun pt ↦ MuTF claim.mu low * ∑ z ∈ range 64,
    WsK g sb P claim z pt * QsK sb P col (low ++ claim.point.take P) z pt) sb acc

/-- **The input end's family** (`4 + sb` plain rounds): the instance rounds on the first four
challenges, then the slot rounds at the instance point `acc.take 4`. -/
def FeK (col : ℕ → K) (claim : KClaim E2) (acc : List E2) : E2 :=
  if acc.length ≤ 4 then FlK (statesOfK g P (inState (P + 4) col) g.d) (P + g.k - 1) claim acc
  else FsK g sb P col claim (acc.take 4) (acc.drop 4)

theorem FsK_plain {β : Type} (qk : β → ℕ → K) (claim : KClaim E2) (low : List E2) :
    PlainFamilyF (fun q acc ↦ FsK g sb P (qk q) claim low acc) 2 sb :=
  cube_plainFamilyF (fun q pt ↦ MuTF claim.mu low * ∑ z ∈ range 64,
      WsK g sb P claim z pt * QsK sb P (qk q) (low ++ claim.point.take P) z pt) sb
    fun _ pre post ↦ PolyLEF.const_mul (PolyLEF.sum _ fun _ _ ↦
      polyLEF_mle_mul _ _ _ _ pre post) _

theorem FeK_nil (col : ℕ → K) (claim : KClaim E2) :
    FeK g sb P col claim [] =
      FlK (statesOfK g P (inState (P + 4) col) g.d) (P + g.k - 1) claim [] := by
  rw [FeK, ite_eq_left (by simp)]

/-- The bits of a committed input state. -/
theorem sbit_inState (h : ℕ) (col : ℕ → K) (m x : ℕ) {j : ℕ} (hj : j < 1600) :
    sbit (inState h col m x) j =
      (col (x + 2 ^ h * (25 * m + j / 64))).toBitVec.getLsbD (j % 64) := by
  rw [sbit, lane_inState _ _ _ _ (by omega)]
  rfl

/-- What a claim reads of the inputs (depth `d`): segment `z / 2^P`'s committed bits. -/
theorem stAt_inputsK (col : ℕ → K) (z i : ℕ) (hi : i < 16) {j : ℕ} (hj : j < 1600) :
    stAt (statesOfK g P (inState (P + 4) col) g.d) (P + g.k - 1) z i j =
      (col (i + 16 * (z % 2 ^ P) + 2 ^ (P + 4) * (25 * (z / 2 ^ P) + j / 64))).toBitVec.getLsbD
        (j % 64) := by
  rw [stAt_statesOfK g P _ g.d z i hi, Nat.sub_self]
  exact sbit_inState (P + 4) col _ _ hj

variable {g sb}

theorem sum_slotWtK (hsb : 25 * 2 ^ g.k ≤ 2 ^ sb) (seg w : List E2) (F : ℕ → ℕ → E2) :
    ∑ o ∈ range (2 ^ sb), ∑ z ∈ range 64, slotWtK g seg w o z * F o z =
      ∑ s ∈ range (2 ^ g.k), eqAtF seg s *
        ∑ z ∈ range 64, ∑ l ∈ range 25, w.getD (64 * l + z) 0 * F (25 * s + l) z := by
  rw [Finset.sum_comm]
  calc ∑ z ∈ range 64, ∑ o ∈ range (2 ^ sb), slotWtK g seg w o z * F o z
      = ∑ z ∈ range 64, ∑ s ∈ range (2 ^ g.k), eqAtF seg s *
          ∑ l ∈ range 25, w.getD (64 * l + z) 0 * F (25 * s + l) z :=
        Finset.sum_congr rfl fun z _ ↦ sum_pickK (fun s l ↦ 25 * s + l) (fun _ _ _ _ ↦ by omega)
          (eqAtF seg) (fun _ l ↦ w.getD (64 * l + z) 0) (fun o ↦ F o z)
    _ = _ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun s _ ↦ (Finset.mul_sum _ _ _).symm

/-- **The claim's positions are the slots' slices** with `2^k` segments on `2^sb` slots. -/
theorem phi_eqK (hsb : 25 * 2 ^ g.k ≤ 2 ^ sb) (col : ℕ → K) (claim : KClaim E2)
    (hshape : ClaimShapeF (P + g.k - 1) claim) {low : List E2} (hlow : low.length = 4) :
    PhiTK (statesOfK g P (inState (P + 4) col) g.d) (P + g.k - 1) claim low =
      ∑ o ∈ range (2 ^ sb), ∑ z ∈ range 64, slotWtK g (claim.point.drop P) claim.weights o z *
        sliceMleF P col (low ++ claim.point.take P) o z := by
  have hpt : claim.point.length = P + g.k := by have := hshape.2.1; have := g.hk; omega
  have hb : (claim.point.take P).length = P := by simp [hpt]
  have hP : P + g.k - 1 + 1 = P + g.k := by have := g.hk; omega
  have hI : ∀ i < 16, PhiIK (statesOfK g P (inState (P + 4) col) g.d) (P + g.k - 1) claim i =
      ∑ z ∈ range (2 ^ (P + g.k)), eqAtF claim.point z *
        GinF P col claim (z / 2 ^ P) (i + 16 * (z % 2 ^ P)) := fun i hi ↦ by
    rw [PhiIK, hP]
    refine Finset.sum_congr rfl fun z _ ↦ congrArg _ (Finset.sum_congr rfl fun j hj ↦ ?_)
    rw [stAt_inputsK g P col z i hi (Finset.mem_range.1 hj)]
  have hphi : PhiTK (statesOfK g P (inState (P + 4) col) g.d) (P + g.k - 1) claim low =
      ∑ z ∈ range (2 ^ (P + g.k)), eqAtF (claim.point.take P ++ claim.point.drop P) z *
        ∑ i ∈ range 16, eqAtF low i * GinF P col claim (z / 2 ^ P) (i + 16 * (z % 2 ^ P)) := by
    have e1 : ∀ i ∈ range (2 ^ 4), eqAtF low i *
        PhiIK (statesOfK g P (inState (P + 4) col) g.d) (P + g.k - 1) claim i =
        ∑ z ∈ range (2 ^ (P + g.k)), eqAtF claim.point z *
          (eqAtF low i * GinF P col claim (z / 2 ^ P) (i + 16 * (z % 2 ^ P))) := fun i hi ↦ by
      rw [hI i (by simpa using Finset.mem_range.1 hi), Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ ↦ by ring
    rw [PhiTK, Finset.sum_congr rfl e1, Finset.sum_comm, List.take_append_drop]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Finset.mul_sum]
    rfl
  rw [hphi, sum_splitK hlow hb (GinF P col claim), sum_slotWtK hsb]
  refine Finset.sum_congr rfl fun s _ ↦ congrArg _ ?_
  simp only [GinF_eq, sliceMleF, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  conv_lhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring

theorem FsK_nil (hsb : 25 * 2 ^ g.k ≤ 2 ^ sb) (col : ℕ → K) (claim : KClaim E2)
    (hshape : ClaimShapeF (P + g.k - 1) claim) {low : List E2} (hlow : low.length = 4) :
    FsK g sb P col claim low [] = MuTF claim.mu low *
      PhiTK (statesOfK g P (inState (P + 4) col) g.d) (P + g.k - 1) claim low := by
  rw [FsK, cubeSumF_nil, ← Finset.mul_sum, phi_eqK P hsb col claim hshape hlow]
  refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun z _ ↦ ?_)
  rw [WsK, QsK, sum_eqAtF_bitsF (Finset.mem_range.1 hu), sum_eqAtF_bitsF (Finset.mem_range.1 hu)]

theorem FeK_plain (hsb : 25 * 2 ^ g.k ≤ 2 ^ sb) {β : Type} (qk : β → ℕ → K) (claim : KClaim E2)
    (hshape : ClaimShapeF (P + g.k - 1) claim) :
    PlainFamilyF (fun q acc ↦ FeK g sb P (qk q) claim acc) 2 (4 + sb) := by
  intro q acc hacc
  beta_reduce
  by_cases h4 : acc.length < 4
  · obtain ⟨h1, h2⟩ := FlK_plain (fun q ↦ statesOfK g P (inState (P + 4) (qk q)) g.d)
      (P + g.k - 1) claim q acc h4
    beta_reduce at h1 h2
    have e : ∀ x, FeK g sb P (qk q) claim (acc ++ [x]) =
        FlK (statesOfK g P (inState (P + 4) (qk q)) g.d) (P + g.k - 1) claim (acc ++ [x]) :=
      fun x ↦ by rw [FeK, ite_eq_left (by simp; omega)]
    refine ⟨h1.congr fun x ↦ (e x).symm, ?_⟩
    rw [e, e, FeK, ite_eq_left (by omega)]
    exact h2
  · have ht : ∀ x : E2, (acc ++ [x]).take 4 = acc.take 4 := fun x ↦
      List.take_append_of_le_length (by omega)
    have hd : ∀ x : E2, (acc ++ [x]).drop 4 = acc.drop 4 ++ [x] := fun x ↦
      List.drop_append_of_le_length (by omega)
    have e : ∀ x, FeK g sb P (qk q) claim (acc ++ [x]) =
        FsK g sb P (qk q) claim (acc.take 4) (acc.drop 4 ++ [x]) := fun x ↦ by
      rw [FeK, ite_eq_right (by simp; omega), ht, hd]
    obtain ⟨h1, h2⟩ := FsK_plain g sb P qk claim (acc.take 4) q (acc.drop 4) (by simp; omega)
    beta_reduce at h1 h2
    refine ⟨h1.congr fun x ↦ (e x).symm, ?_⟩
    rw [e, e, ← h2]
    by_cases h5 : acc.length = 4
    · rw [FeK, ite_eq_left (by omega), FlK, cubeSumF_full _ h5, List.take_of_length_le (by omega),
        List.drop_eq_nil_of_le (by omega), FsK_nil P hsb (qk q) claim hshape h5]
    · rw [FeK, ite_eq_right (by omega)]

theorem segPtK_eq {point : List E2} (h : point.length = P + g.k) :
    segPtK g P point = point.drop P := by
  refine List.ext_getElem (by simp [segPtK, h]) fun n h1 h2 ↦ ?_
  simp only [segPtK, List.getElem_map, List.getElem_range, List.getElem_drop]
  exact List.getD_eq_getElem _ _ _

/-- **The input end's weight is the slots' weight**: `spWtK` at `(r'_seg, w, ϱs)` is `W̃_z(ϱs)`. -/
theorem spWtK_eq (hsb : 25 * 2 ^ g.k ≤ 2 ^ sb) (claim : KClaim E2) (slot : List E2) (z : ℕ) :
    spWtK g (claim.point.drop P) claim.weights slot z = WsK g sb P claim z slot := by
  rw [WsK, Finset.sum_congr rfl fun o _ ↦ mul_comm (eqAtF slot o) _]
  symm
  exact (sum_pickK (N := 2 ^ sb) (fun s l ↦ 25 * s + l) (fun _ _ _ _ ↦ by omega)
    (eqAtF (claim.point.drop P)) (fun _ l ↦ claim.weights.getD (64 * l + z) 0)
    (eqAtF slot)).trans
      (Finset.sum_congr rfl fun _ _ ↦ congrArg _ (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _))

/-- The slices at `(λ, r_pack, ϱ)` are `S̃_z(ϱ)`. -/
theorem slices_eqK (col : ℕ → K) {a slot : List E2} (ha : a.length = P + 4)
    (hslot : slot.length = sb) (z : ℕ) :
    ∑ n ∈ range (2 ^ (P + 4 + sb)), eqAtF (a ++ slot) n * bitF ((col n).toBitVec.getLsbD z) =
      QsK sb P col a z slot := by
  rw [← hslot, col_splitF ha, QsK, hslot]
  rfl

/-- **The final check** of the input end: with true slices at `(λ, r_pack, ϱs)`, the check gives
the family's last claim. -/
theorem final_spK (hsb : 25 * 2 ^ g.k ≤ 2 ^ sb) (col : ℕ → K) (claim : KClaim E2)
    (hshape : ClaimShapeF (P + g.k - 1) claim) {lv slices : List E2} (hlv : lv.length = 4 + sb)
    (value : E2)
    (hs : SlicesTrue6 (P + 4 + sb) col (lv.take 4 ++ claim.point.take P ++ lv.drop 4) slices)
    (hc : multilinearEvalF claim.mu (lv.take 4) *
      ∑ z ∈ range 64, spWtK g (segPtK g P claim.point) claim.weights (lv.drop 4) z *
        slices.getD z 0 = value) :
    value = FeK g sb P col claim lv := by
  have hpt : claim.point.length = P + g.k := by have := hshape.2.1; have := g.hk; omega
  have hsb1 := g.one_le_sb hsb
  have hlow : (lv.take 4).length = 4 := by simp only [List.length_take, hlv]; omega
  have hslot : (lv.drop 4).length = sb := by simp only [List.length_drop, hlv]; omega
  have ha : (lv.take 4 ++ claim.point.take P).length = P + 4 := by
    simp only [List.length_append, List.length_take, hlv, hpt]; omega
  rw [FeK, ite_eq_right (by omega), FsK, cubeSumF_full _ hslot, ← hc,
    multilinearEvalF_mu hshape.1 hlow, segPtK_eq P hpt]
  refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun z hz ↦ ?_)
  have hz' := Finset.mem_range.1 hz
  rw [spWtK_eq P hsb claim _ z, hs.2.2 z hz', slices_eqK P col ha hslot z]

end End

/-! ## The caller's zero test -/

section Caller

variable (g : SegShape)

/-- **The `k`-segment sponge relation**: at every step, segment `m + 1`'s committed input is `d`
rounds of segment `m`'s (`m < 2^k - 1`). -/
def RegionValidK (h : ℕ) (col : ℕ → K) : Prop :=
  ∀ x < 2 ^ h, ∀ m < 2 ^ g.k - 1,
    inState h col (m + 1) x = roundsFrom (g.d * m) g.d (inState h col m x)

/-- The mismatch of table `t < 25(2^k - 1)`: segment `t / 25`'s output lane `t % 25` against the
committed input of segment `t / 25 + 1` (slot `t + 25`). -/
def midDeltaK (h : ℕ) (col : ℕ → K) (t x : ℕ) : E2 :=
  kF (laneWord (roundsFrom (g.d * (t / 25)) g.d (inState h col (t / 25) x)) (t % 25)) +
    kF (col (x + 2 ^ h * (t + 25)))

/-- **The caller's zero-test table** with `2^k` segments: table `t < 25(2^k - 1)` the middle
mismatches, table `25(2^k - 1) + ℓ` (`ℓ < nt`) the tied lane's mismatch against the last
segment's output, index `x + 2^h·t`. -/
def callDeltaK (h nt : ℕ) (col : ℕ → K) (Y : ℕ → ℕ → K) (w : ℕ) : E2 :=
  if w / 2 ^ h < 25 * (2 ^ g.k - 1) then midDeltaK g h col (w / 2 ^ h) (w % 2 ^ h)
  else if w / 2 ^ h < 25 * (2 ^ g.k - 1) + nt then
    kF (Y (w / 2 ^ h - 25 * (2 ^ g.k - 1)) (w % 2 ^ h)) +
      kF (laneWord (roundsFrom (g.d * (2 ^ g.k - 1)) g.d
        (inState h col (2 ^ g.k - 1) (w % 2 ^ h))) (w / 2 ^ h - 25 * (2 ^ g.k - 1)))
  else 0

theorem keccakF_roundsFrom (s : KeccakState) : keccakF1600 s = roundsFrom 0 24 s := by
  rw [keccakF_eq]
  exact (roundsFrom_add 0 12 12 s).symm

/-- `keccakF` is the last segment's `d` rounds after the first `2^k - 1` segments'. -/
theorem keccakF_eqK (s : KeccakState) :
    keccakF1600 s =
      roundsFrom (g.d * (2 ^ g.k - 1)) g.d (roundsFrom 0 (g.d * (2 ^ g.k - 1)) s) := by
  have h24 : g.d * (2 ^ g.k - 1) + g.d = 24 := by
    calc g.d * (2 ^ g.k - 1) + g.d = g.d * (2 ^ g.k - 1 + 1) := by ring
      _ = g.d * 2 ^ g.k := by rw [Nat.sub_add_cancel g.one_le_pow]
      _ = 24 := g.hd
  have h1 := roundsFrom_add 0 (g.d * (2 ^ g.k - 1)) g.d s
  rw [zero_add, h24] at h1
  rw [← h1, keccakF_roundsFrom]

/-- **The committed inputs of a valid region**: segment `m`'s input is `d·m` rounds of the step's
input. -/
theorem inState_of_regionValidK (h : ℕ) (col : ℕ → K) (H : RegionValidK g h col) {m : ℕ}
    (hm : m < 2 ^ g.k) :
    ∀ x < 2 ^ h, inState h col m x = roundsFrom 0 (g.d * m) (inState h col 0 x) := by
  induction m with
  | zero => intro x _; rw [Nat.mul_zero]; rfl
  | succ m ih =>
    intro x hx
    rw [H x hx m (by omega), ih (by omega) x hx, mul_add, mul_one, roundsFrom_add, zero_add]

theorem colIdx_ltK {h sb x t : ℕ} (hx : x < 2 ^ h) (ht : t < 2 ^ sb) :
    x + 2 ^ h * t < 2 ^ (h + sb) := by
  have : 2 ^ h * (t + 1) ≤ 2 ^ h * 2 ^ sb := Nat.mul_le_mul_left _ ht
  rw [pow_add]
  rw [mul_add, mul_one] at this
  omega

/-- **A vanishing table** is a valid region with true tied lanes. -/
theorem valid_of_callDeltaK_zero {sb h nt : ℕ} {col : ℕ → K} {Y : ℕ → ℕ → K}
    (hsb : 25 * 2 ^ g.k ≤ 2 ^ sb) (hnt : nt ≤ 25)
    (hz : ZeroOnF (callDeltaK g h nt col Y) [] (h + sb)) :
    RegionValidK g h col ∧ Lvm.KG.OutRel h nt col Y := by
  rw [zeroOnF_nil] at hz
  have hK := g.one_le_pow
  have at_ : ∀ x < 2 ^ h, ∀ t < 2 ^ sb, callDeltaK g h nt col Y (x + 2 ^ h * t) = 0 :=
    fun x hx t ht ↦ hz _ (colIdx_ltK hx ht)
  have hmid : ∀ x < 2 ^ h, ∀ m < 2 ^ g.k - 1, ∀ l < 25,
      laneWord (roundsFrom (g.d * m) g.d (inState h col m x)) l =
        col (x + 2 ^ h * (25 * m + l + 25)) := by
    intro x hx m hm l hl
    have := at_ x hx (25 * m + l) (by omega)
    have h1 : 25 * m + l < 25 * (2 ^ g.k - 1) := by omega
    have e1 : (25 * m + l) / 25 = m := by omega
    have e2 : (25 * m + l) % 25 = l := by omega
    simp only [callDeltaK, Lvm.KG.idx_div h hx, Lvm.KG.idx_mod h hx, h1, ite_true, midDeltaK, e1,
      e2] at this
    exact (algebraMap K E2).injective (addF_eq_zero_iff.1 this)
  have hv : RegionValidK g h col := by
    intro x hx m hm
    refine Vector.ext fun l hl ↦ ?_
    rw [← LeanVM.Protocol.KeccakGkr.lane_eq _ hl, ← LeanVM.Protocol.KeccakGkr.lane_eq _ hl,
      lane_inState h col (m + 1) x hl, show 25 * (m + 1) + l = 25 * m + l + 25 by ring,
      ← hmid x hx m hm l hl, laneWord, Lvm.KG.lane_ofLane']
  refine ⟨hv, fun l hl x hx ↦ ?_⟩
  have := at_ x hx (25 * (2 ^ g.k - 1) + l) (by omega)
  simp only [callDeltaK, Lvm.KG.idx_div h hx, Lvm.KG.idx_mod h hx,
    show ¬ 25 * (2 ^ g.k - 1) + l < 25 * (2 ^ g.k - 1) by omega, ite_false,
    show 25 * (2 ^ g.k - 1) + l < 25 * (2 ^ g.k - 1) + nt by omega, ite_true,
    Nat.add_sub_cancel_left] at this
  rw [(algebraMap K E2).injective (addF_eq_zero_iff.1 this), keccakF_eqK g,
    ← inState_of_regionValidK g h col hv (by omega : 2 ^ g.k - 1 < 2 ^ g.k) x hx]

/-- **The table's extension vanishes at `r`** when the head's start claims and the tied lanes'
claims hold there. -/
theorem callDeltaK_zeroOn {sb h nt : ℕ} {col : ℕ → K} {Y : ℕ → ℕ → K} {r v : List E2}
    (hr : r.length = h) (hnt : nt ≤ 25) (hout : outClaimsTrueK g h (inState h col) r v)
    (hmid : midAgreeK g h (inState h col) r)
    (htied : ∀ l < nt, stepMleK h r (Y l) = v.getD l 0) :
    ZeroOnF (callDeltaK g h nt col Y) r (h + sb) := by
  intro t _
  unfold foldTF
  rw [hr]
  have e : ∀ w ∈ range (2 ^ h), callDeltaK g h nt col Y (w + 2 ^ h * t) =
      if t < 25 * (2 ^ g.k - 1) then midDeltaK g h col t w
      else if t < 25 * (2 ^ g.k - 1) + nt then
        kF (Y (t - 25 * (2 ^ g.k - 1)) w) + kF (laneWord (roundsFrom (g.d * (2 ^ g.k - 1)) g.d
          (inState h col (2 ^ g.k - 1) w)) (t - 25 * (2 ^ g.k - 1)))
      else 0 := by
    intro w hw
    have hw' := Finset.mem_range.1 hw
    rw [callDeltaK, Lvm.KG.idx_div h hw', Lvm.KG.idx_mod h hw']
  rw [Finset.sum_congr rfl fun w hw ↦ by rw [e w hw]]
  split_ifs with h1 h2
  · have hm' : t / 25 < 2 ^ g.k - 1 := by omega
    have hl' : t % 25 < 25 := Nat.mod_lt _ (by norm_num)
    have hm : stepMleK h r (fun x ↦ laneWord (roundsFrom (g.d * (t / 25)) g.d
          (inState h col (t / 25) x)) (t % 25)) =
        stepMleK h r (fun x ↦ col (x + 2 ^ h * (t + 25))) := by
      have := hmid (t / 25) hm' (t % 25) hl'
      have ef : (fun x ↦ col (x + 2 ^ h * (t + 25))) =
          fun x ↦ laneWord (inState h col (t / 25 + 1) x) (t % 25) :=
        funext fun x ↦ by
          rw [LeanVM.Protocol.KeccakGkr.laneWord_inState h col _ x hl',
            show 25 * (t / 25 + 1) + t % 25 = t + 25 by omega]
      rw [ef]
      exact this
    simp only [stepMleK] at hm
    simp only [midDeltaK, mul_add, Finset.sum_add_distrib, hm]
    exact CharTwo.add_self_eq_zero _
  · have h3 := htied (t - 25 * (2 ^ g.k - 1)) (by omega)
    have h4 : stepMleK h r (fun x ↦ laneWord (roundsFrom (g.d * (2 ^ g.k - 1)) g.d
        (inState h col (2 ^ g.k - 1) x)) (t - 25 * (2 ^ g.k - 1))) =
        v.getD (t - 25 * (2 ^ g.k - 1)) 0 := hout _ (by omega)
    simp only [stepMleK] at h3 h4
    simp only [mul_add, Finset.sum_add_distrib, h3, h4]
    exact CharTwo.add_self_eq_zero _
  · simp

end Caller

/-! ## The statement -/

/-- **The claims the `k`-segment sponge caller leaves** (`h` row bits, `sb` slot bits, `nt` tied
lanes): the opening's word claim `sp̃(r, ϱm) = c_out`, the 64 slice claims, the tied lanes'
claims at `r`. -/
def SpongeClaimsK (sb h nt : ℕ) (sp : ℕ → K) (Y : ℕ → ℕ → K) (out : SpOut) : Prop :=
  ColTrue (h + sb) sp (out.1 ++ out.2.2.1.ϱm, out.2.2.1.cout) ∧
    SlicesTrue6 (h + sb) sp out.2.2.2.pt out.2.2.2.s ∧
    ∀ l < nt, stepMleK h out.1 (Y l) = out.2.1.getD l 0

/-- The lengths of the `k`-segment sponge caller's output. -/
def SpongeShapeK (g : SegShape) (sb h : ℕ) (out : SpOut) : Prop :=
  out.1.length = h ∧ out.2.1.length = 25 ∧ out.2.2.1.sl.length = g.k + 5 ∧
    ClaimShapeF (h - 4 + g.k - 1) out.2.2.1.claim ∧ out.2.2.1.ϱm.length = sb ∧
    out.2.2.2.ϱ.length = 4 + sb ∧ out.2.2.2.pt.length = h + sb ∧ out.2.2.2.s.length = 64

/-- **The `k`-segment sponge caller** (statement): `spCallerK g sb h` with `nt` tied lanes, from
doom of the `k`-segment sponge relation (`RegionValidK`, `OutRel`) and `R` to doom of
`SpongeClaimsK` and `R`; lead `0`; every group `≤ εS`; the follower's lead `T` after the slices. -/
def SpongeSpecStmtK (g : SegShape) (sb h nt : ℕ) : Prop :=
  ∀ {β : Type} [Finite β] (C : List Ev → Set β), Stable C → (∀ hh, (C hh).ncard ≤ 1) →
    ∀ (sp : β → ℕ → K) (Y : β → ℕ → ℕ → K) (R : β → Prop) (T : ℝ≥0∞), T ≤ εS →
      Nonempty (Spec (spCallerK g sb h)
        (Doomed C (fun q ↦ RegionValidK g h (sp q) ∧ Lvm.KG.OutRel h nt (sp q) (Y q) ∧ R q))
        (fun out hist ↦ SpongeShapeK g sb h out ∧
          Doomed C (fun q ↦ SpongeClaimsK sb h nt (sp q) (Y q) out ∧ R q) hist) εS 0 T)

/-! ## The sponge batch in the doom calculus -/

variable {β : Type} {C : List Ev → Set β} [Finite β]

open Classical in
/-- **The input end** (`spongeEndK`): `4 + sb` plain rounds (`c = 2`), the 64 slices, the check.
From doom of the claim after the layers on the inputs `inState` to doom of the slice claims.
Lead `0`; the follower's `T` after the slices. -/
noncomputable def endSpecK (g : SegShape) (sb : ℕ) (hsb : 25 * 2 ^ g.k ≤ 2 ^ sb)
    (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop) (qk : β → ℕ → K) (P : ℕ)
    (claim : KClaim E2) (hshape : ClaimShapeF (P + g.k - 1) claim) {T : ℝ≥0∞} (hT : T ≤ εS) :
    Spec (spongeEndK g sb P claim)
      (Doomed C (fun q ↦
        ClaimTrueF (statesOfK g P (inState (P + 4) (qk q)) g.d) (P + g.k - 1) claim ∧ R q))
      (fun en h ↦ en.ϱ.length = 4 + sb ∧ en.pt.length = P + 4 + sb ∧ en.s.length = 64 ∧
        Doomed C (fun q ↦ SlicesTrue6 (P + 4 + sb) (qk q) en.pt en.s ∧ R q) h) εS 0 T :=
  ((sumcheckGSpec (T := 0) hst hcard R (FeK_plain P hsb qk claim hshape) (count := 3)
      (by norm_num) (by norm_num) (g := gC2) (by norm_num) errG_c2 (4 + sb) [] claim.value
      (by simp)).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv, hR⟩ ↦
      ⟨by rw [ClaimTrueF, ← FlK_nil, ← FeK_nil]; exact hv, hR⟩)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun lv ↦
  if hy : lv.1.length = 4 + sb then
    ((e2ReadsSpec (T := T) hst _ hT 63).mono (fun _ hd ↦ hd.2) (fun _ _ h' ↦ h') le_rfl le_rfl
      le_rfl).bind' fun s ↦
    (Spec.require
      (Pre := fun h ↦ s.length = 63 + 1 ∧
        Doomed C (fun q ↦ lv.2 = FeK g sb P (qk q) claim ([] ++ lv.1) ∧ R q) h)
      (Post := fun _ h ↦ s.length = 63 + 1 ∧ Doomed C (fun q ↦
        SlicesTrue6 (P + 4 + sb) (qk q) (lv.1.take 4 ++ claim.point.take P ++ lv.1.drop 4) s ∧
          R q) h)
      fun _ hd hc ↦ ⟨hd.1, Doomed.mono hd.2 fun q ⟨hs, hR⟩ ↦ ⟨by
        rw [List.nil_append]
        exact final_spK P hsb (qk q) claim hshape hy _ hs hc, hR⟩⟩).bind' fun _ ↦
    (Spec.ret (⟨lv.1, lv.1.take 4 ++ claim.point.take P ++ lv.1.drop 4, s⟩ : EndOut)).mono
      (fun _ hd ↦ ⟨hy, by
        simp only [List.length_append, List.length_take, List.length_drop, hy, hshape.2.1]
        omega, hd.1, hd.2⟩)
      (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hy hd.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl

/-- What the `k`-segment sponge core leaves: the lengths, and doom of the opening's word claim at
`(r, ϱm)` and the slice claims. -/
abbrev CorePostK (g : SegShape) (sb P : ℕ) (sp : β → ℕ → K) (R : β → Prop) (r : List E2)
    (res : HeadOut × EndOut) (hist : List Ev) : Prop :=
  res.1.sl.length = g.k + 5 ∧ ClaimShapeF (P + g.k - 1) res.1.claim ∧ res.1.ϱm.length = sb ∧
    res.2.ϱ.length = 4 + sb ∧ res.2.pt.length = P + 4 + sb ∧ res.2.s.length = 64 ∧
    Doomed C (fun q ↦ ColTrue (P + 4 + sb) (sp q) (r ++ res.1.ϱm, res.1.cout) ∧
      SlicesTrue6 (P + 4 + sb) (sp q) res.2.pt res.2.s ∧ R q) hist

open Classical in
/-- **The `k`-segment sponge core** (`spongeCoreK`): `headSpecK` on the inputs `inState`
(segment `m`'s lanes are slots `25m + ℓ`), then `endSpecK`. Lead `0`; the follower's `T` after
the slices. -/
noncomputable def coreSpecK (g : SegShape) (sb : ℕ) (hsb : 25 * 2 ^ g.k ≤ 2 ^ sb)
    (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop) (sp : β → ℕ → K) (P : ℕ)
    {r v : List E2} (hr : r.length = P + 4) (hv : v.length = 25) {T : ℝ≥0∞} (hT : T ≤ εS) :
    Spec (spongeCoreK g sb P r v)
      (Doomed C (fun q ↦ outClaimsTrueK g (P + 4) (inState (P + 4) (sp q)) r v ∧
        midAgreeK g (P + 4) (inState (P + 4) (sp q)) r ∧ R q))
      (CorePostK (C := C) g sb P sp R r) εS 0 T :=
  (headSpecK (T := 0) g sb hsb hst hcard R (fun q ↦ inState (P + 4) (sp q)) sp P
      (fun _ _ _ _ _ _ hl ↦ LeanVM.Protocol.KeccakGkr.laneWord_inState _ _ _ _ hl)
      hr hv zero_le).bind' fun hd ↦
  if hh : hd.sl.length = g.k + 5 ∧ ClaimShapeF (P + g.k - 1) hd.claim ∧ hd.ϱm.length = sb then
    ((endSpecK (T := T) g sb hsb hst hcard
        (fun q ↦ stepMleK (P + 4 + sb) (r ++ hd.ϱm) (sp q) = hd.cout ∧ R q) sp P hd.claim
        hh.2.1 hT).mono
      (fun _ hp ↦ hp.2.2.2) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun en ↦
    (Spec.ret (hd, en)).mono
      (fun _ hp ↦ ⟨hh.1, hh.2.1, hh.2.2, hp.1, hp.2.1, hp.2.2.1,
        Doomed.mono hp.2.2.2 fun _ ⟨hcol, hs, hR⟩ ↦ ⟨hs, hcol.2, hR⟩⟩)
      (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hh ⟨hp.1, hp.2.1, hp.2.2.1⟩) (fun _ _ h' ↦ h') le_rfl le_rfl
    le_rfl

theorem spCallerK_eq (g : SegShape) (sb P : ℕ) :
    spCallerK g sb (P + 4) = (e2Samples gC1 (P + 3 + 1) >>= fun r ↦ e2Reads (24 + 1) >>= fun v ↦
      spongeCoreK g sb P r v >>= fun res ↦ pure (r, v, res)) := by
  rw [spCallerK, Nat.add_sub_cancel]

/-- What the `k`-segment sponge caller leaves (`SpongeSpecStmtK`'s postcondition). -/
abbrev SpPostK (g : SegShape) (sb h nt : ℕ) (sp : β → ℕ → K) (Y : β → ℕ → ℕ → K)
    (R : β → Prop) (out : SpOut) (hist : List Ev) : Prop :=
  SpongeShapeK g sb h out ∧ Doomed C (fun q ↦ SpongeClaimsK sb h nt (sp q) (Y q) out ∧ R q) hist

open Classical in
/-- **The `k`-segment sponge caller** (`spCallerK g sb (P + 4)`): `r` (the zero test of
`callDeltaK`, `c = 1`), the 25 scalars, the core. Lead `0`; the follower's `T` after the
slices. -/
noncomputable def spongeSpecWK (g : SegShape) (sb : ℕ) (hsb : 25 * 2 ^ g.k ≤ 2 ^ sb)
    (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (P nt : ℕ) (hnt : nt ≤ 25) (sp : β → ℕ → K)
    (Y : β → ℕ → ℕ → K) (R : β → Prop) {T : ℝ≥0∞} (hT : T ≤ εS) :
    Spec (spCallerK g sb (P + 4))
      (Doomed C (fun q ↦ RegionValidK g (P + 4) (sp q) ∧ Lvm.KG.OutRel (P + 4) nt (sp q) (Y q) ∧
        R q))
      (SpPostK (C := C) g sb (P + 4) nt sp Y R) εS 0 T :=
  Spec.congr (spCallerK_eq g sb P).symm <|
  ((zeroSpecE2 (T := 0) hst hcard (g := gC1) (by norm_num)
      (fun q ↦ callDeltaK g (P + 4) nt (sp q) (Y q)) R (n := P + 4 + sb) (m := P + 3) (by omega)
      errG_c1).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hz, hR⟩ ↦
      ⟨(valid_of_callDeltaK_zero g hsb hnt hz).1, (valid_of_callDeltaK_zero g hsb hnt hz).2, hR⟩)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun r ↦
  if hr : r.length = P + 4 then
    ((e2ReadsSpec (T := 0) hst
        (fun q ↦ ZeroOnF (callDeltaK g (P + 4) nt (sp q) (Y q)) r (P + 4 + sb) ∧ R q) zero_le
        24).mono
      (fun _ hd ↦ hd.2) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun v ↦
    if hv : v.length = 25 then
      ((coreSpecK (T := T) g sb hsb hst hcard
          (fun q ↦ (∀ l < nt, stepMleK (P + 4) r (Y q l) = v.getD l 0) ∧ R q) sp P hr hv hT).mono
        (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hout, hmid, htied, hR⟩ ↦
          ⟨callDeltaK_zeroOn g hr hnt hout hmid htied, hR⟩)
        (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun res ↦
      (Spec.ret (r, v, res)).mono
        (fun _ hp ↦ ⟨⟨hr, hv, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1⟩,
          Doomed.mono hp.2.2.2.2.2.2 fun q ⟨⟨hcol, hs, htied⟩, hR⟩ ↦ ⟨hcol, hs, htied, hR⟩⟩)
        (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hd ↦ hv hd.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hr hd.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl

/-- **The `k`-segment sponge caller** (`SpongeSpecStmtK`): `spCallerK g sb h` with `nt ≤ 25` tied
lanes and `25·2^k ≤ 2^sb`. -/
theorem spongeSpecK (g : SegShape) (sb h nt : ℕ) (hh : 4 ≤ h) (hnt : nt ≤ 25)
    (hsb : 25 * 2 ^ g.k ≤ 2 ^ sb) : SpongeSpecStmtK g sb h nt := by
  obtain ⟨P, rfl⟩ : ∃ P, h = P + 4 := ⟨h - 4, by omega⟩
  intro β _ C hst hcard sp Y R T hT
  exact ⟨spongeSpecWK g sb hsb hst hcard P nt hnt sp Y R hT⟩

/-! ## Instances -/

/-- At `SegShape.v1` and six slot bits the input end is `spongeEnd6`. -/
theorem spongeEndK_v1 (P : ℕ) (claim : KClaim E2) :
    spongeEndK SegShape.v1 6 P claim = spongeEnd6 P claim := rfl

/-- **Regression control**: at `SegShape.v1` and six slot bits the caller is `spCaller6`. -/
theorem spCallerK_v1 (h : ℕ) : spCallerK SegShape.v1 6 h = spCaller6 h := by
  simp only [spCallerK, spCaller6, spongeCoreK, spongeCore6, kHeadK_v1, spongeEndK_v1]

theorem regionValidK_v1 (h : ℕ) (col : ℕ → K) :
    RegionValidK SegShape.v1 h col ↔ RegionValid h col := by
  constructor
  · intro H x hx
    exact H x hx 0 (by decide)
  · intro H x hx m hm
    have hm0 : m = 0 := by
      have : m < 1 := hm
      omega
    subst hm0
    exact H x hx

/-- **The frozen statement from the generic one**: `SpongeSpecStmt h nt` (`Lvm6KStmt`) follows
from `spongeSpecK` at `SegShape.v1` and six slot bits. -/
theorem spongeSpec6_of_K (h nt : ℕ) (hh : 4 ≤ h) (hnt : nt ≤ 25) : SpongeSpecStmt h nt := by
  intro β _ C hst hcard sp Y R T hT
  obtain ⟨S⟩ := spongeSpecK SegShape.v1 6 h nt hh hnt (by decide) C hst hcard sp Y R T hT
  exact ⟨Spec.congr (spCallerK_v1 h) (S.mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv, ho, hR⟩ ↦ ⟨(regionValidK_v1 h (sp q)).1 hv, ho, hR⟩)
    (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl)⟩

/-- The `k`-segment sponge caller at 6 rounds × 4 segments and seven slot bits. -/
theorem spongeSpec_d6 (h nt : ℕ) (hh : 4 ≤ h) (hnt : nt ≤ 25) :
    SpongeSpecStmtK SegShape.d6 7 h nt :=
  spongeSpecK SegShape.d6 7 h nt hh hnt (by norm_num [SegShape.d6])

/-- At 3 rounds × 8 segments and eight slot bits. -/
theorem spongeSpec_d3 (h nt : ℕ) (hh : 4 ≤ h) (hnt : nt ≤ 25) :
    SpongeSpecStmtK SegShape.d3 8 h nt :=
  spongeSpecK SegShape.d3 8 h nt hh hnt (by norm_num [SegShape.d3])

/-- At 12 rounds × 2 segments and six slot bits. -/
theorem spongeSpec_v1K (h nt : ℕ) (hh : 4 ≤ h) (hnt : nt ≤ 25) :
    SpongeSpecStmtK SegShape.v1 6 h nt :=
  spongeSpecK SegShape.v1 6 h nt hh hnt (by norm_num [SegShape.v1])

end Lvm6.KG
