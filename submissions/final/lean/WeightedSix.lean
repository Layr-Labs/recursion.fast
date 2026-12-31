import WeightedBoundary
import SixCheckpointFastLayers

/-!
# The homogeneous rider rounds on the shape-B sponge layers

The equality-weighted zerocheck and product-tree riders of the four-checkpoint layers send quadratic rounds in the
homogeneous form of `WeightedFamily` (from soispoke's `91c692a6-0699-40bf-9d5f-538f6ec86fed`, which applied it to the
six-checkpoint layers). This module collects

* the families and starting values of the two warped riders (`zRound_family`, `treeRound_family`, `treeRound_nil`,
  `zRound_start`) and the error unit of a quadratic round of group `gC3` (`errG_q3`);
* the compiled twins: `fWarp` (the homogeneous point in the word field, `fWarp_dec`, with one square root per
  coordinate since `√(1 + z) = 1 + √z`) and the fast tree boundaries `fTreeEndW`, `fTreeLastW`
  (`tw_treeEndWE`, `tw_treeLastWE`).
-/

set_option autoImplicit false

namespace Lvm6.KBB.Six

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front Lvm.E2V Lvm6.Ride
open Lvm.ASM (εS)
open scoped ENNReal

section Warped

variable {β : Type}

theorem zRound_family (rd : Rider β) (z x : List E2) :
    PlainFamilyF (fun q acc ↦ WeightedFamily.zRound rd z x q acc) 2 z.length :=
  WeightedFamily.weightedSum_family WeightedFamily.third z (fun q u ↦ rd.G q (x ++ u))

theorem treeRound_family (leaf : β → ℕ → E2) (d : ℕ) (z : List E2) :
    PlainFamilyF (fun q acc ↦ WeightedFamily.treeRound leaf d z q acc) 2 z.length :=
  WeightedFamily.weightedSum_family WeightedFamily.third z
    (fun q p ↦ Tree.mle (leaf q) (d+1) (p ++ [0]) * Tree.mle (leaf q) (d+1) (p ++ [1]))

theorem treeRound_nil (leaf : β → ℕ → E2) {d : ℕ} (hd : d < 7) {z : List E2} (hz : z.length = d) (q : β) :
    WeightedFamily.treeRound leaf d z q [] = Tree.mle (leaf q) d z := by
  subst hz
  exact WeightedFamily.tree_start leaf WeightedFamily.third WeightedFamily.third_ne_zero
    WeightedFamily.third_ne_one z hd q

theorem zRound_start (rd : Rider β) (p z x : List E2) (hp : p.length = 16) (hz : z.length = 5)
    (hx : x.length = 16) (q : β) :
    rd.zEq (p ++ z) q x = WeightedFamily.zRound rd z x q [] :=
  WeightedFamily.zero_start rd WeightedFamily.third WeightedFamily.third_ne_zero WeightedFamily.third_ne_one
    p z x hp hz hx q

/-- A quadratic position round at `gC3` (two bits, as `gC2`). -/
theorem errG_q3 : ((1 : ℕ) : ℝ≥0∞) * errG gC3 2 + 0 ≤ εS := errG_c2

end Warped

end Lvm6.KBB.Six

namespace Lvm6.KBB.Six.Fast
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.V Lvm6.VBMulti Lvm6.Ride Finset

/-! ## The homogeneous point in the word field -/

theorem sqrtE2_one_add (x : E2) : WeightedFamily.sqrtE2 (1 + x) = 1 + WeightedFamily.sqrtE2 x := by
  unfold WeightedFamily.sqrtE2
  rw [add_pow_char_pow, one_pow]

/-- The endpoint factors in the word field: one square root, `√(1 + z) = 1 + √z`. -/
def fRootPair (z : FE2) : FE2 × FE2 :=
  let s := WeightedFamily.sqrtFE2 z
  (1 + s, s)

theorem fRootPair_dec (z : FE2) :
    (FE2.toE2 (fRootPair z).1, FE2.toE2 (fRootPair z).2) = WeightedFamily.rootPair (FE2.toE2 z) := by
  simp only [fRootPair, WeightedFamily.rootPair, toE2_add', toE2_one', WeightedFamily.toE2_sqrtFE2,
    sqrtE2_one_add]

/-- `warp` in the word field. -/
def fWarp (z s : List FE2) : Option (FE2 × List FE2) := WeightedFamily.coordinates (z.map fRootPair) s

/-- The decoding of a homogeneous point. -/
def warpD (r : FE2 × List FE2) : E2 × List E2 := (FE2.toE2 r.1, r.2.map FE2.toE2)

theorem coordinates_map : ∀ (ps : List (FE2 × FE2)) (ts : List FE2),
    WeightedFamily.coordinates (ps.map fun r ↦ (FE2.toE2 r.1, FE2.toE2 r.2)) (ts.map FE2.toE2) =
      (WeightedFamily.coordinates ps ts).map warpD
  | [], [] => by simp [WeightedFamily.coordinates, warpD]
  | [], _ :: _ => by simp [WeightedFamily.coordinates]
  | _ :: _, [] => by simp [WeightedFamily.coordinates]
  | (a, b) :: ps, t :: ts => by
    have ih := coordinates_map ps ts
    have hd : FE2.toE2 a + (FE2.toE2 b - FE2.toE2 a) * FE2.toE2 t = FE2.toE2 (a + (b - a) * t) := by
      rw [toE2_add', toE2_mul', FE2.toE2_sub]
    have hz : FE2.toE2 (a + (b - a) * t) = 0 ↔ a + (b - a) * t = 0 :=
      ⟨fun h ↦ FE2.toE2_injective (h.trans toE2_zero'.symm), fun h ↦ by rw [h, toE2_zero']⟩
    simp only [List.map_cons, WeightedFamily.coordinates, WeightedFamily.scale, hd, hz, ih]
    by_cases h0 : a + (b - a) * t = 0
    · simp only [h0, if_true, Option.map_none]
    · simp only [h0, if_false]
      cases WeightedFamily.coordinates ps ts with
      | none => rfl
      | some r =>
        simp only [Option.map_some, warpD, List.map_cons, div_eq_mul_inv, ← coe_tE]
        rw [map_mul, map_pow, map_mul, map_mul, map_inv₀]

theorem fWarp_dec (z s : List FE2) :
    WeightedFamily.warp (z.map FE2.toE2) (s.map FE2.toE2) = (fWarp z s).map warpD := by
  have hz : (z.map FE2.toE2).map WeightedFamily.rootPair =
      (z.map fRootPair).map fun r ↦ (FE2.toE2 r.1, FE2.toE2 r.2) := by
    simp only [List.map_map, Function.comp_def, fRootPair_dec]
  unfold WeightedFamily.warp fWarp
  rw [hz, coordinates_map]

/-! ## The tree boundaries -/

theorem twW_failR {α γ : Type} {R : ByteArray → γ → α → Prop} :
    Twin R (VerifierProgram.fail : VerifierProgram α) (fun _ _ => none) := by
  intro π tr
  rw [replayP_fail]
  exact Option.Rel.none

/-- Fast `treeEndW`. -/
def fTreeEndW (m : FE2) (z s : List FE2) (V : FE2) : VF (FE2 × List FE2 × FE2) :=
  match fWarp z s with
  | none => fun _ _ => none
  | some (scale, u) =>
    VF.bind (fE2Reads 2) fun t => VF.bind (fE2Sample gC1) fun ρ' => VF.bind (fE2Sample gC1) fun σ =>
    VF.pure (V + m * (scale * (t.getD 0 0 * t.getD 1 0)) + σ * ((1 + ρ') * t.getD 0 0 + ρ' * t.getD 1 0),
      u ++ [ρ'], σ)

theorem tw_treeEndW (m : FE2) (z s : List FE2) (V : FE2) :
    TwinF aeD (WeightedFamily.treeEndW (FE2.toE2 m) (z.map FE2.toE2) (s.map FE2.toE2) (FE2.toE2 V))
      (fTreeEndW m z s V) := by
  unfold WeightedFamily.treeEndW fTreeEndW
  rw [fWarp_dec]
  cases fWarp z s with
  | none => exact twW_failR
  | some r =>
    obtain ⟨scale, u⟩ := r
    simp only [Option.map_some, warpD]
    exact tw_bind (tw_e2Reads 2) fun t => tw_bind (tw_e2Sample gC1) fun ρ' => tw_bind (tw_e2Sample gC1) fun σ =>
      tw_pure (by simp only [aeD, toE2_add', toE2_mul', toE2_getD, toE2_one', List.map_append, List.map_cons,
        List.map_nil])

/-- Fast `treeLastW`. -/
def fTreeLastW (m : FE2) (z s : List FE2) (V : FE2) : VF (FE2 × List FE2 × FE2) :=
  match fWarp z s with
  | none => fun _ _ => none
  | some (scale, u) =>
    VF.bind (fE2Reads 2) fun t => VF.bind (fE2Sample gC1) fun ρ' =>
    VF.pure (V + m * (scale * (t.getD 0 0 * t.getD 1 0)), u ++ [ρ'], (1 + ρ') * t.getD 0 0 + ρ' * t.getD 1 0)

theorem tw_treeLastW (m : FE2) (z s : List FE2) (V : FE2) :
    TwinF aeD (WeightedFamily.treeLastW (FE2.toE2 m) (z.map FE2.toE2) (s.map FE2.toE2) (FE2.toE2 V))
      (fTreeLastW m z s V) := by
  unfold WeightedFamily.treeLastW fTreeLastW
  rw [fWarp_dec]
  cases fWarp z s with
  | none => exact twW_failR
  | some r =>
    obtain ⟨scale, u⟩ := r
    simp only [Option.map_some, warpD]
    exact tw_bind (tw_e2Reads 2) fun t => tw_bind (tw_e2Sample gC1) fun ρ' =>
      tw_pure (by simp only [aeD, toE2_add', toE2_mul', toE2_getD, toE2_one', List.map_append, List.map_cons,
        List.map_nil])

theorem tw_treeEndWE (m : FE2) (z s : List FE2) (V : FE2) (mE : E2) (zE sE : List E2) (VE : E2)
    (hm : mE = FE2.toE2 m) (hz : zE = z.map FE2.toE2) (hs : sE = s.map FE2.toE2) (hV : VE = FE2.toE2 V) :
    TwinF aeD (WeightedFamily.treeEndW mE zE sE VE) (fTreeEndW m z s V) := by
  subst hm hz hs hV
  exact tw_treeEndW m z s V

theorem tw_treeLastWE (m : FE2) (z s : List FE2) (V : FE2) (mE : E2) (zE sE : List E2) (VE : E2)
    (hm : mE = FE2.toE2 m) (hz : zE = z.map FE2.toE2) (hs : sE = s.map FE2.toE2) (hV : VE = FE2.toE2 V) :
    TwinF aeD (WeightedFamily.treeLastW mE zE sE VE) (fTreeLastW m z s V) := by
  subst hm hz hs hV
  exact tw_treeLastW m z s V

/-! ## Controls -/

/-- (+) The word-field root pair of `0` is `(1, 0)`. -/
theorem fRootPair_zero_dec : WeightedFamily.rootPair (0 : E2) = (1, 0) := by
  simp [WeightedFamily.rootPair, WeightedFamily.sqrtE2_one, WeightedFamily.sqrtE2_zero]

/-- (−) A singular coordinate (`scale = 0`) has no homogeneous point. -/
theorem coordinates_singular :
    WeightedFamily.coordinates [((1 : E2), (0 : E2))] [(1 : E2)] = none := by
  simp [WeightedFamily.coordinates, WeightedFamily.scale]

end Lvm6.KBB.Six.Fast
