-- New for lvm6 C11 (U3): the head of the `k`-segment sponge GKR with unpacked layers (`kHeadU`):
-- the packed head's start and middle opening, the first claim carrying the whole instance point,
-- the `d` unpacked layers.
import Lvm6KHeadG
import Lvm6KULayer

/-!
# The head with unpacked layers

`kHeadK` (`Lvm6KHeadG`) with `layersU` for `layers6Sh`: the start `G(gSegK) D(k + 4)`, `c_st`, the
first claim (its point the whole instance `inst` then `r_seg`, no instance weights: refv's
`verify_on` at `pack_bits = 0`), the `d` unpacked layers, the opening of the segment inputs on
`2^sb` slots (`sb` rounds, `c_out`), unchanged.

* `firstClaimU`, **`toPackedU_firstClaimU`** (its packed reading is the packed head's first claim,
  so `zeroOn_of_firstK` applies), `firstClaimU_shape`;
* `kHeadU`, `HeadPostU`, **`headSpecU`** (`headSpecK` with `layersSpecU`).
-/

set_option autoImplicit false

namespace Lvm6.KG

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (States stAt laneWord segStateS)
open Lvm.E2V Lvm6.KPack Lvm6.K
open Lvm.ASM (εS)
open Finset
open scoped ENNReal

/-! ## The first claim -/

/-- **The unpacked first claim** at the shape `sh`: the value of `firstClaimSF`, its point the
whole instance point `inst` then `segment`, no instance weights. -/
def firstClaimU (sh : LeanVM.Protocol.KeccakGkr.Shape) (inst segment lanesPt output : List E2)
    (committed : E2) : KClaim E2 :=
  ⟨committed + (eqKernelF segment).getD (sh.segments - 1) 0 * dotF ((eqKernelF lanesPt).take 25)
    output, [], inst ++ segment, firstWeightsF lanesPt⟩

/-- **The unpacked first claim read as a packed one is the packed first claim.** -/
theorem toPackedU_firstClaimU (sh : LeanVM.Protocol.KeccakGkr.Shape) {inst : List E2}
    (segment lanesPt output : List E2) (committed : E2) (hi : 4 ≤ inst.length) :
    toPackedU (firstClaimU sh inst segment lanesPt output committed) =
      firstClaimSF sh inst segment lanesPt output committed := by
  simp only [toPackedU, firstClaimU, firstClaimSF, List.take_append_of_le_length hi,
    List.drop_append_of_le_length hi]

/-- The unpacked first claim has `P + 4 + k` coordinates and 1600 weights. -/
theorem firstClaimU_shape (g : SegShape) {P : ℕ} {inst segment : List E2}
    (lanesPt output : List E2) (committed : E2) (hi : inst.length = P + 4)
    (hs : segment.length = g.k) :
    ClaimShapeU (P + 4 + g.k) (firstClaimU g.sh inst segment lanesPt output committed) :=
  ⟨by simp [firstClaimU, hi, hs], by
    rw [firstClaimU, firstWeightsF, List.length_map, List.length_range]; rfl⟩

/-! ## The head program -/

/-- **The head with `2^k` segments and unpacked layers** for a batch of `2^(P+4)` rows at `inst`
with the output lanes `output`: `G(gSegK) D(k + 4)` → `(r_seg, r_lane)`, `c_st`, the unpacked
first claim, `d` unpacked layers, the opening of the segment inputs on `2^sb` slots (`sb` rounds,
`c_out`). -/
def kHeadU (g : SegShape) (sb P : ℕ) (inst output : List E2) : VerifierProgram HeadOut :=
  gPoint (gSegK g) (g.k + 4) >>= fun sl ↦
  e2Read >>= fun cst ↦
  layersU g P (List.range g.d)
    (firstClaimU g.sh inst (sl.take g.k) (sl.drop g.k) output cst) >>= fun claim ↦
  sumcheckE2 gC2 cst 3 (List.replicate sb none) >>= fun om ↦
  e2Read >>= fun cout ↦
  VerifierProgram.require (midWtK g (sl.take g.k) (sl.drop g.k) om.1 * cout = om.2) >>= fun _ ↦
  pure ⟨sl, cst, claim, om.1, cout⟩

variable {β : Type} {C : List Ev → Set β} [Finite β]

/-- What the unpacked head leaves: the lengths (the claim's point `P + 4 + k` coordinates), and
doom of "the packed reading of the claim after the layers holds of the inputs `I` and the
opening's word claim holds". -/
abbrev HeadPostU (g : SegShape) (sb P : ℕ) (I : β → ℕ → ℕ → KeccakState) (col : β → ℕ → K)
    (R : β → Prop) (inst : List E2) (out : HeadOut) (hist : List Ev) : Prop :=
  out.sl.length = g.k + 5 ∧ ClaimShapeU (P + 4 + g.k) out.claim ∧ out.ϱm.length = sb ∧
    Doomed C (fun q ↦ ClaimTrueF (statesOfK g P (I q) g.d) (P + g.k - 1) (toPackedU out.claim) ∧
      stepMleK (P + 4 + sb) (inst ++ out.ϱm) (col q) = out.cout ∧ R q) hist

open Classical in
/-- **The head with `2^k` segments and unpacked layers** (`kHeadU`): from doom of the start claims
at `inst` on inputs `I` whose segments `1 … 2^k - 1` are the table's slots `25m + ℓ` to
`HeadPostU`. Lead `0`; groups: the start `G(gSegK) D(k + 4)` (numerator `k + 5`), the unpacked
layers', the `sb` slot rounds `(2, 2)`; the follower's `T` after `c_out`. -/
noncomputable def headSpecU (g : SegShape) (sb : ℕ) (hsb : 25 * 2 ^ g.k ≤ 2 ^ sb) (hst : Stable C)
    (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop) (I : β → ℕ → ℕ → KeccakState)
    (col : β → ℕ → K) (P : ℕ)
    (hI : ∀ q x m, 1 ≤ m → m < 2 ^ g.k → ∀ l < 25,
      laneWord (I q m x) l = col q (x + 2 ^ (P + 4) * (25 * m + l)))
    {inst output : List E2} (hi : inst.length = P + 4) (ho : output.length = 25) {T : ℝ≥0∞}
    (hT : T ≤ εS) :
    Spec (kHeadU g sb P inst output)
      (Doomed C (fun q ↦ outClaimsTrueK g (P + 4) (I q) inst output ∧
        midAgreeK g (P + 4) (I q) inst ∧ R q))
      (HeadPostU (C := C) g sb P I col R inst) εS 0 T :=
  let δ : β → ℕ → E2 := fun q ↦ startDeltaK g (P + 4) (I q) inst output
  ((gPointSpec (T := 0) hst hcard (gSegK_le g) (g.k + 4) (ZeroAliveF δ R (g.k + 5)) (errG 0 1)
      (fun acc q hq ↦ zeroAliveG_escape (g := 0) (by norm_num) δ R (g.k + 5) acc q hq)
      εS_lt_one (grp_le (grpEps_segK g))).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨_, hz, hR⟩ ↦
      (claims_of_zeroOnK g (P + 4) (I q) inst output hz).imp_right (⟨·, hR⟩))
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun sl ↦
  if hsl : sl.length = g.k + 4 + 1 then
    have hs : (sl.take g.k).length = g.k := by simp only [List.length_take, hsl]; omega
    have hl : (sl.drop g.k).length = 5 := by simp only [List.length_drop, hsl]; omega
    ((e2ReadSpec (T := 0) hst (fun q ↦ ZeroAliveF δ R (g.k + 5) sl q) zero_le).mono
      (fun _ hd ↦ hd.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun cst ↦
    (Spec.congr (by rw [g.range_d])
      ((layersSpecU (T := 0) g hst hcard
          (fun q ↦ OpenTrueK g (P + 4) (I q) inst (sl.take g.k) (sl.drop g.k) cst ∧ R q)
          I P errG_c2' (g.d - 1) 0 (by have := g.d_pos; omega) _
          (firstClaimU_shape g (sl.drop g.k) output cst hi hs)).mono
        (fun _ hd ↦ Doomed.mono hd fun q ⟨hct, hop, hR⟩ ↦
          ⟨by omega, by
            rw [toPackedU_firstClaimU _ _ _ _ _ (by omega : 4 ≤ inst.length)] at hct
            have := zeroOn_of_firstK g P (I q) hi hs hl ho _ hop hct
            rwa [List.take_append_drop] at this, hR⟩)
        (fun _ _ h ↦ h) le_rfl le_rfl le_rfl)).bind' fun claim ↦
    if hc : ClaimShapeU (P + 4 + g.k) claim then
      let R' : β → Prop := fun q ↦
        ClaimTrueF (statesOfK g P (I q) g.d) (P + g.k - 1) (toPackedU claim) ∧ R q
      ((sumcheckGSpec (T := 0) hst hcard R'
          (FmK_plain g sb (P + 4) col inst (sl.take g.k) (sl.drop g.k))
          (count := 3) (by norm_num) (by norm_num) (g := gC2) (by norm_num) errG_c2 sb [] cst
          (by simp)).mono
        (fun _ (hd : ClaimShapeU (P + 4 + g.k) claim ∧ Doomed C _ _) ↦
          Doomed.mono hd.2 fun q ⟨hv, hct, hR⟩ ↦
          ⟨hct, by
            rw [OpenTrueK, hv, FmK_nil hsb]
            refine Finset.sum_congr rfl fun m hm ↦ congrArg _ (Finset.sum_congr rfl fun l hl ↦ ?_)
            have hm' := Finset.mem_range.1 hm
            rw [show (fun x ↦ col q (x + 2 ^ (P + 4) * (25 * (m + 1) + l))) =
                (fun x ↦ laneWord (I q (m + 1) x) l) from funext fun x ↦
                  (hI q x (m + 1) (by omega) (by omega) l (Finset.mem_range.1 hl)).symm], hR⟩)
        (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun om ↦
      if hom : om.1.length = sb then
        ((e2ReadSpec (T := T) hst _ hT).mono (fun _ hd ↦ hd.2) (fun _ _ h ↦ h) le_rfl le_rfl
          le_rfl).bind' fun cout ↦
        (Spec.require
          (Pre := Doomed C (fun q ↦ om.2 = FmK g sb (P + 4) (col q) inst (sl.take g.k)
            (sl.drop g.k) ([] ++ om.1) ∧ R' q))
          (Post := fun _ h ↦ Doomed C (fun q ↦
            ClaimTrueF (statesOfK g P (I q) g.d) (P + g.k - 1) (toPackedU claim) ∧
              stepMleK (P + 4 + sb) (inst ++ om.1) (col q) = cout ∧ R q) h)
          fun _ hd hcheck ↦ Doomed.mono hd fun q ⟨hct, hcol, hR⟩ ↦ ⟨by
            rw [List.nil_append, FmK, cubeSumF_full _ hom, ← hcheck, WmK_eq hsb,
              QmK_full _ hi hom, hcol], hct, hR⟩).bind' fun _ ↦
        (Spec.ret (Post := HeadPostU (C := C) g sb P I col R inst)
          (⟨sl, cst, claim, om.1, cout⟩ : HeadOut)).mono
          (fun _ hd ↦ ⟨hsl, hc, hom, hd⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
      else Spec.dead.mono (fun _ hd ↦ hom hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hd ↦ hc hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hsl hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end Lvm6.KG
