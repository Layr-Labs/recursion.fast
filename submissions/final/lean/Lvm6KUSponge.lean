-- New for lvm6 C11 (U4): the sponge batch with `2^k` segments and unpacked layers: the input end
-- over `2^sb` slots with no instance rounds (`spongeEndU`), the core, the caller with the packed
-- caller's zero test (`spCallerU`), statement `SpongeSpecStmtU`.
import Lvm6KSpongeG
import Lvm6KUHead

/-!
# The sponge batch with unpacked layers

`Lvm6KSpongeG` with `kHeadU` for `kHeadK`. The claim after the unpacked layers carries the whole
instance point, so the input end has no instance rounds and no `μ̃(low)` factor (refv's `mu = ONE`):
`sb` slot rounds, the 64 slices, the check `Σ_z spWtK·s_z = value`, the slice point
`point[..P + 4] ++ ϱ`. Its algebra is the packed end's slot algebra (`phi_eqK`, `WsK`, `QsK`,
`spWtK_eq`, `slices_eqK`) at `low := point.take 4` on the claim's packed reading `toPackedU`.

* `claimSum_eq_PhiTK`; the slot rounds' family `FsU` (`FsU_plain`, **`FsU_nil`**), `final_spU`;
* `spongeEndU`, `endSpecU`; `spongeCoreU`, `coreSpecU`;
* `spCallerU`, `SpongeShapeU`, `SpongeSpecStmtU`, `spongeSpecWU` (the zero test `callDeltaK`,
  `RegionValidK`, `OutRel` and `SpongeClaimsK` unchanged), **`spongeSpecU`**, `spongeSpecU_d6`
  (shape B: 6 rounds × 4 segments, seven slot bits).
-/

set_option autoImplicit false

namespace Lvm6.KG

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (States stAt laneWord inState)
open Lvm.E2V Lvm6.KPack Lvm6.K
open Lvm.ASM (εS)
open Finset
open scoped ENNReal

/-! ## Programs -/

/-- **The sponge's input end with unpacked layers**: `sb` plain slot rounds (no instance rounds:
the claim's point binds the instance), 64 slices, the final check over slots `25m + ℓ` with the
segment coordinates after the first `P + 4`; the slice point is the claim's first `P + 4`
coordinates, then the slot challenges. -/
def spongeEndU (g : SegShape) (sb P : ℕ) (claim : KClaim E2) : VerifierProgram EndOut :=
  sumcheckE2 gC2 claim.value 3 (List.replicate sb none) >>= fun lv ↦
  e2Reads 64 >>= fun s ↦
  VerifierProgram.require
    (∑ z ∈ range 64, spWtK g (segPtK g (P + 4) claim.point) claim.weights lv.1 z * s.getD z 0 =
      lv.2) >>= fun _ ↦
  pure ⟨lv.1, claim.point.take (P + 4) ++ lv.1, s⟩

/-- **The sponge core** with `2^k` segments and unpacked layers: the head, then the input end. -/
def spongeCoreU (g : SegShape) (sb P : ℕ) (inst output : List E2) :
    VerifierProgram (HeadOut × EndOut) :=
  kHeadU g sb P inst output >>= fun hd ↦ spongeEndU g sb P hd.claim >>= fun en ↦ pure (hd, en)

/-- **The sponge caller** with `2^k` segments and unpacked layers: `h` instance coordinates
(`G(1)` each), 25 scalars, the core. -/
def spCallerU (g : SegShape) (sb h : ℕ) : VerifierProgram SpOut :=
  e2Samples gC1 h >>= fun r ↦
  e2Reads 25 >>= fun v ↦
  spongeCoreU g sb (h - 4) r v >>= fun res ↦
  pure (r, v, res)

/-! ## The input end's algebra -/

/-- A claim with the instance weights `eq(low)` is its instance restrictions extended at `low`. -/
theorem claimSum_eq_PhiTK (st : States) (P' : ℕ) (claim : KClaim E2) {low : List E2}
    (hlow : low.length = 4) :
    claimSumF st P' claim.point (eqKernelF low) claim.weights = PhiTK st P' claim low := by
  rw [PhiTK, claimSumF]
  simp only [PhiIK, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun z _ ↦
    Finset.sum_congr rfl fun j _ ↦ ?_
  rw [eqKernelF_getD, hlow, ite_eq_left (by simpa using Finset.mem_range.1 hi)]
  ring

section End

variable (g : SegShape) (sb P : ℕ)

/-- **The input end's slot family** at the instance point `low` (`FsK` without the `μ̃(low)`
factor); `claim` is the packed reading of the claim after the layers. -/
def FsU (col : ℕ → K) (claim : KClaim E2) (low acc : List E2) : E2 :=
  cubeSumF (fun pt ↦ ∑ z ∈ range 64,
    WsK g sb P claim z pt * QsK sb P col (low ++ claim.point.take P) z pt) sb acc

/-- The slot family is a plain family of degree 2 over `sb` rounds. -/
theorem FsU_plain {β : Type} (qk : β → ℕ → K) (claim : KClaim E2) (low : List E2) :
    PlainFamilyF (fun q acc ↦ FsU g sb P (qk q) claim low acc) 2 sb :=
  cube_plainFamilyF _ sb fun _ pre post ↦ PolyLEF.sum _ fun _ _ ↦ polyLEF_mle_mul _ _ _ _ pre post

variable {g sb}

/-- **The slot family at no challenge is the claim's sum on the inputs**: at `low` the claim's
first four coordinates, `FsU` of the packed reading is the packed reading's sum. -/
theorem FsU_nil (hsb : 25 * 2 ^ g.k ≤ 2 ^ sb) (col : ℕ → K) (c : KClaim E2)
    (hs : ClaimShapeU (P + 4 + g.k) c) :
    FsU g sb P col (toPackedU c) (c.point.take 4) [] =
      claimSumF (statesOfK g P (inState (P + 4) col) g.d) (P + g.k - 1)
        (toPackedU c).point (toPackedU c).mu c.weights := by
  have hs' : ClaimShapeU (P + g.k - 1 + 5) c := ⟨by have := g.hk; rw [hs.1]; omega, hs.2⟩
  have hlow : (c.point.take 4).length = 4 := by simp only [List.length_take, hs.1]; omega
  rw [FsU, cubeSumF_nil, show (toPackedU c).mu = eqKernelF (c.point.take 4) from rfl,
    show c.weights = (toPackedU c).weights from rfl, claimSum_eq_PhiTK _ _ _ hlow,
    phi_eqK P hsb col (toPackedU c) (toPackedU_shape hs') hlow]
  refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun z _ ↦ ?_
  rw [WsK, QsK, sum_eqAtF_bitsF (Finset.mem_range.1 hu), sum_eqAtF_bitsF (Finset.mem_range.1 hu)]

/-- **The final check** of the unpacked input end: with true slices at
`(point[..P + 4], ϱ)`, the check gives the slot family's last claim. -/
theorem final_spU (hsb : 25 * 2 ^ g.k ≤ 2 ^ sb) (col : ℕ → K) (c : KClaim E2)
    (hs : ClaimShapeU (P + 4 + g.k) c) {lv slices : List E2} (hlv : lv.length = sb) (value : E2)
    (hS : SlicesTrue6 (P + 4 + sb) col (c.point.take (P + 4) ++ lv) slices)
    (hc : ∑ z ∈ range 64, spWtK g (segPtK g (P + 4) c.point) c.weights lv z * slices.getD z 0 =
      value) :
    value = FsU g sb P col (toPackedU c) (c.point.take 4) lv := by
  have hta : c.point.take 4 ++ (toPackedU c).point.take P = c.point.take (P + 4) := by
    rw [Nat.add_comm P 4, List.take_add]
    rfl
  have hd : (toPackedU c).point.drop P = c.point.drop (P + 4) := by
    simp only [toPackedU, List.drop_drop, Nat.add_comm 4 P]
  have ha : (c.point.take 4 ++ (toPackedU c).point.take P).length = P + 4 := by
    rw [hta, List.length_take, hs.1]; omega
  rw [FsU, cubeSumF_full _ hlv, ← hc, segPtK_eq (P + 4) hs.1]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have e1 : spWtK g (c.point.drop (P + 4)) c.weights lv z = WsK g sb P (toPackedU c) z lv := by
    rw [← spWtK_eq P hsb (toPackedU c) lv z, hd]
    rfl
  rw [e1, hS.2.2 z (Finset.mem_range.1 hz), ← slices_eqK P col ha hlv z, hta]

end End

/-! ## The statement -/

/-- The lengths of the unpacked `k`-segment sponge caller's output: `SpongeShapeK`'s layout with
the claim's whole point (`h + k` coordinates) and `sb` input-end challenges. -/
def SpongeShapeU (g : SegShape) (sb h : ℕ) (out : SpOut) : Prop :=
  out.1.length = h ∧ out.2.1.length = 25 ∧ out.2.2.1.sl.length = g.k + 5 ∧
    ClaimShapeU (h + g.k) out.2.2.1.claim ∧ out.2.2.1.ϱm.length = sb ∧
    out.2.2.2.ϱ.length = sb ∧ out.2.2.2.pt.length = h + sb ∧ out.2.2.2.s.length = 64

/-- **The unpacked `k`-segment sponge caller** (statement): `spCallerU g sb h` with `nt` tied
lanes, from doom of the `k`-segment sponge relation (`RegionValidK`, `OutRel`) and `R` to doom of
`SpongeClaimsK` and `R`; lead `0`; every group `≤ εS`; the follower's lead `T` after the
slices. -/
def SpongeSpecStmtU (g : SegShape) (sb h nt : ℕ) : Prop :=
  ∀ {β : Type} [Finite β] (C : List Ev → Set β), Stable C → (∀ hh, (C hh).ncard ≤ 1) →
    ∀ (sp : β → ℕ → K) (Y : β → ℕ → ℕ → K) (R : β → Prop) (T : ℝ≥0∞), T ≤ εS →
      Nonempty (Spec (spCallerU g sb h)
        (Doomed C (fun q ↦ RegionValidK g h (sp q) ∧ Lvm.KG.OutRel h nt (sp q) (Y q) ∧ R q))
        (fun out hist ↦ SpongeShapeU g sb h out ∧
          Doomed C (fun q ↦ SpongeClaimsK sb h nt (sp q) (Y q) out ∧ R q) hist) εS 0 T)

/-! ## The sponge batch in the doom calculus -/

variable {β : Type} {C : List Ev → Set β} [Finite β]

open Classical in
/-- **The unpacked input end** (`spongeEndU`): `sb` plain slot rounds (`c = 2`), the 64 slices,
the check. From doom of "the packed reading of the claim after the layers holds of the inputs
`inState`" to doom of the slice claims. Lead `0`; the follower's `T` after the slices. -/
noncomputable def endSpecU (g : SegShape) (sb : ℕ) (hsb : 25 * 2 ^ g.k ≤ 2 ^ sb)
    (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop) (qk : β → ℕ → K) (P : ℕ)
    (claim : KClaim E2) (hshape : ClaimShapeU (P + 4 + g.k) claim) {T : ℝ≥0∞} (hT : T ≤ εS) :
    Spec (spongeEndU g sb P claim)
      (Doomed C (fun q ↦
        ClaimTrueF (statesOfK g P (inState (P + 4) (qk q)) g.d) (P + g.k - 1) (toPackedU claim) ∧
          R q))
      (fun en h ↦ en.ϱ.length = sb ∧ en.pt.length = P + 4 + sb ∧ en.s.length = 64 ∧
        Doomed C (fun q ↦ SlicesTrue6 (P + 4 + sb) (qk q) en.pt en.s ∧ R q) h) εS 0 T :=
  ((sumcheckGSpec (T := 0) hst hcard R
      (FsU_plain g sb P qk (toPackedU claim) (claim.point.take 4)) (count := 3)
      (by norm_num) (by norm_num) (g := gC2) (by norm_num) errG_c2 sb [] claim.value
      (by simp)).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv, hR⟩ ↦
      ⟨hv.trans (FsU_nil P hsb (qk q) claim hshape), hR⟩)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun lv ↦
  if hy : lv.1.length = sb then
    ((e2ReadsSpec (T := T) hst _ hT 63).mono (fun _ hd ↦ hd.2) (fun _ _ h' ↦ h') le_rfl le_rfl
      le_rfl).bind' fun s ↦
    (Spec.require
      (Pre := fun h ↦ s.length = 63 + 1 ∧
        Doomed C (fun q ↦
          lv.2 = FsU g sb P (qk q) (toPackedU claim) (claim.point.take 4) ([] ++ lv.1) ∧ R q) h)
      (Post := fun _ h ↦ s.length = 63 + 1 ∧ Doomed C (fun q ↦
        SlicesTrue6 (P + 4 + sb) (qk q) (claim.point.take (P + 4) ++ lv.1) s ∧ R q) h)
      fun _ hd hc ↦ ⟨hd.1, Doomed.mono hd.2 fun q ⟨hs, hR⟩ ↦ ⟨by
        rw [List.nil_append]
        exact final_spU P hsb (qk q) claim hshape hy _ hs hc, hR⟩⟩).bind' fun _ ↦
    (Spec.ret (⟨lv.1, claim.point.take (P + 4) ++ lv.1, s⟩ : EndOut)).mono
      (fun _ hd ↦ ⟨hy, by
        simp only [List.length_append, List.length_take, hy, hshape.1]
        omega, hd.1, hd.2⟩)
      (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hy hd.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl

/-- What the unpacked `k`-segment sponge core leaves: the lengths, and doom of the opening's word
claim at `(r, ϱm)` and the slice claims. -/
abbrev CorePostU (g : SegShape) (sb P : ℕ) (sp : β → ℕ → K) (R : β → Prop) (r : List E2)
    (res : HeadOut × EndOut) (hist : List Ev) : Prop :=
  res.1.sl.length = g.k + 5 ∧ ClaimShapeU (P + 4 + g.k) res.1.claim ∧ res.1.ϱm.length = sb ∧
    res.2.ϱ.length = sb ∧ res.2.pt.length = P + 4 + sb ∧ res.2.s.length = 64 ∧
    Doomed C (fun q ↦ ColTrue (P + 4 + sb) (sp q) (r ++ res.1.ϱm, res.1.cout) ∧
      SlicesTrue6 (P + 4 + sb) (sp q) res.2.pt res.2.s ∧ R q) hist

open Classical in
/-- **The unpacked `k`-segment sponge core** (`spongeCoreU`): `headSpecU` on the inputs `inState`
(segment `m`'s lanes are slots `25m + ℓ`), then `endSpecU`. Lead `0`; the follower's `T` after
the slices. -/
noncomputable def coreSpecU (g : SegShape) (sb : ℕ) (hsb : 25 * 2 ^ g.k ≤ 2 ^ sb)
    (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop) (sp : β → ℕ → K) (P : ℕ)
    {r v : List E2} (hr : r.length = P + 4) (hv : v.length = 25) {T : ℝ≥0∞} (hT : T ≤ εS) :
    Spec (spongeCoreU g sb P r v)
      (Doomed C (fun q ↦ outClaimsTrueK g (P + 4) (inState (P + 4) (sp q)) r v ∧
        midAgreeK g (P + 4) (inState (P + 4) (sp q)) r ∧ R q))
      (CorePostU (C := C) g sb P sp R r) εS 0 T :=
  (headSpecU (T := 0) g sb hsb hst hcard R (fun q ↦ inState (P + 4) (sp q)) sp P
      (fun _ _ _ _ _ _ hl ↦ LeanVM.Protocol.KeccakGkr.laneWord_inState _ _ _ _ hl)
      hr hv zero_le).bind' fun hd ↦
  if hh : hd.sl.length = g.k + 5 ∧ ClaimShapeU (P + 4 + g.k) hd.claim ∧ hd.ϱm.length = sb then
    ((endSpecU (T := T) g sb hsb hst hcard
        (fun q ↦ stepMleK (P + 4 + sb) (r ++ hd.ϱm) (sp q) = hd.cout ∧ R q) sp P hd.claim
        hh.2.1 hT).mono
      (fun _ hp ↦ hp.2.2.2) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun en ↦
    (Spec.ret (hd, en)).mono
      (fun _ hp ↦ ⟨hh.1, hh.2.1, hh.2.2, hp.1, hp.2.1, hp.2.2.1,
        Doomed.mono hp.2.2.2 fun _ ⟨hcol, hs, hR⟩ ↦ ⟨hs, hcol.2, hR⟩⟩)
      (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hh ⟨hp.1, hp.2.1, hp.2.2.1⟩) (fun _ _ h' ↦ h') le_rfl le_rfl
    le_rfl

/-- `spCallerU` at `P + 4` coordinates, with the literal lengths `zeroSpecE2` and `e2ReadsSpec`
expect. -/
theorem spCallerU_eq (g : SegShape) (sb P : ℕ) :
    spCallerU g sb (P + 4) = (e2Samples gC1 (P + 3 + 1) >>= fun r ↦ e2Reads (24 + 1) >>= fun v ↦
      spongeCoreU g sb P r v >>= fun res ↦ pure (r, v, res)) := by
  rw [spCallerU, Nat.add_sub_cancel]

/-- What the unpacked `k`-segment sponge caller leaves (`SpongeSpecStmtU`'s postcondition). -/
abbrev SpPostU (g : SegShape) (sb h nt : ℕ) (sp : β → ℕ → K) (Y : β → ℕ → ℕ → K)
    (R : β → Prop) (out : SpOut) (hist : List Ev) : Prop :=
  SpongeShapeU g sb h out ∧ Doomed C (fun q ↦ SpongeClaimsK sb h nt (sp q) (Y q) out ∧ R q) hist

open Classical in
/-- **The unpacked `k`-segment sponge caller** (`spCallerU g sb (P + 4)`): `r` (the zero test of
`callDeltaK`, `c = 1`), the 25 scalars, the core. Lead `0`; the follower's `T` after the
slices. -/
noncomputable def spongeSpecWU (g : SegShape) (sb : ℕ) (hsb : 25 * 2 ^ g.k ≤ 2 ^ sb)
    (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (P nt : ℕ) (hnt : nt ≤ 25) (sp : β → ℕ → K)
    (Y : β → ℕ → ℕ → K) (R : β → Prop) {T : ℝ≥0∞} (hT : T ≤ εS) :
    Spec (spCallerU g sb (P + 4))
      (Doomed C (fun q ↦ RegionValidK g (P + 4) (sp q) ∧ Lvm.KG.OutRel (P + 4) nt (sp q) (Y q) ∧
        R q))
      (SpPostU (C := C) g sb (P + 4) nt sp Y R) εS 0 T :=
  Spec.congr (spCallerU_eq g sb P).symm <|
  ((zeroSpecE2 (T := 0) hst hcard (g := gC1) (by norm_num)
      (fun q ↦ callDeltaK g (P + 4) nt (sp q) (Y q)) R (n := P + 4 + sb) (m := P + 3) (by omega)
      errG_c1).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hz, hR⟩ ↦
      (valid_of_callDeltaK_zero g hsb hnt hz).imp_right (⟨·, hR⟩))
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun r ↦
  if hr : r.length = P + 4 then
    ((e2ReadsSpec (T := 0) hst
        (fun q ↦ ZeroOnF (callDeltaK g (P + 4) nt (sp q) (Y q)) r (P + 4 + sb) ∧ R q) zero_le
        24).mono
      (fun _ hd ↦ hd.2) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun v ↦
    if hv : v.length = 25 then
      ((coreSpecU (T := T) g sb hsb hst hcard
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

/-- **The unpacked `k`-segment sponge caller** (`SpongeSpecStmtU`): `spCallerU g sb h` with
`nt ≤ 25` tied lanes and `25·2^k ≤ 2^sb`. -/
theorem spongeSpecU (g : SegShape) (sb h nt : ℕ) (hh : 4 ≤ h) (hnt : nt ≤ 25)
    (hsb : 25 * 2 ^ g.k ≤ 2 ^ sb) : SpongeSpecStmtU g sb h nt := by
  obtain ⟨P, rfl⟩ := Nat.exists_eq_add_of_le' hh
  intro β _ C hst hcard sp Y R T hT
  exact ⟨spongeSpecWU g sb hsb hst hcard P nt hnt sp Y R hT⟩

/-- The unpacked `k`-segment sponge caller at 6 rounds × 4 segments and seven slot bits
(shape B). -/
theorem spongeSpecU_d6 (h nt : ℕ) (hh : 4 ≤ h) (hnt : nt ≤ 25) :
    SpongeSpecStmtU SegShape.d6 7 h nt :=
  spongeSpecU SegShape.d6 7 h nt hh hnt (by norm_num [SegShape.d6])

end Lvm6.KG
