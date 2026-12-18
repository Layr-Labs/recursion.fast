import Lvm6KMultiTwB
import SixCheckpointExit
import WeightedRoot

/-!
# Compiled twins of the A-layer position stage

* `aColG`: the A-layer functional's entry with the weights and the equality table as functions (`aCol_eq`), its
  image under a ring map (`map_aColG`) and its congruence in both tables (`aColG_congr`).
* `aFunArr`: the functional over a weight array and the precomputed equality table of the nine position
  challenges (`aFunArr_dec`).
* `fPositionCarry`, `fPositionTail`: the pivots (`tw_positionCarry`, `tw_positionTail`); the next claim's weights
  are materialized (`WRep.mat`).
* `fWarp`: the homogeneous point of a weighted segment in the word field (`fWarp_dec`), with `sqrtFE2`;
  `fTreeEndW`, `fTreeLastW` (`tw_treeEndW`, `tw_treeLastW`).
-/

set_option autoImplicit false

namespace Lvm6.KBB.Six.Fast
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.V Lvm6.VBMulti Lvm6.Ride Finset

/-! ## The functional with tables as functions -/

section Gen

variable {F F' : Type} [Field F] [Field F']

/-- `aCol` with the weights `W` (bit index) and the equality table `E` (read at slots mod 512) as functions. -/
def aColG (W E : ℕ → F) (c1 m0 m1 beta : F) (x y z : ℕ) : F :=
  let lam := m1 * c1
  let w := fun x' ↦ W (64 * (x' + 5 * y) + z)
  let e := fun h' ↦ E (aSlot h' y z % 512)
  match x with
  | 0 => aCb beta 0 y * e 0 + aCm m0 m1 2 y * e 2 * w 3 + lam * (w 0 + w 3)
  | 1 => aCm m0 m1 0 y * e 0 * w 4 + aCm m0 m1 1 y * e 1 * w 0 + lam * (w 1 + w 4)
  | 2 => aCb beta 1 y * e 1 + lam * (w 2 + w 0)
  | 3 => aCm m0 m1 1 y * e 1 * w 1 + aCm m0 m1 2 y * e 2 * w 2 + lam * (w 3 + w 1)
  | _ => aCb beta 2 y * e 2 + lam * (w 4 + w 2)

theorem aCol_eq (w p : List F) (m0 m1 beta : F) (x y z : ℕ) :
    aCol w p m0 m1 beta x y z = aColG (fun i ↦ w.getD i 0) (eqAtF p) (aC1 p) m0 m1 beta x y z := by
  unfold aCol aColG aW aE
  rcases x with _ | _ | _ | _ | _ <;> rfl

theorem map_aColG (φ : F →+* F') (W E : ℕ → F) (c1 m0 m1 beta : F) (x y z : ℕ) :
    φ (aColG W E c1 m0 m1 beta x y z) =
      aColG (fun i ↦ φ (W i)) (fun i ↦ φ (E i)) (φ c1) (φ m0) (φ m1) (φ beta) x y z := by
  unfold aColG aCm aCb
  rcases x with _ | _ | _ | _ | _ <;> simp only [map_add, map_mul, map_pow, apply_ite φ]

theorem aColG_congr {W W' E E' : ℕ → F} (hW : ∀ i, W i = W' i) (hE : ∀ s < 512, E s = E' s)
    (c1 m0 m1 beta : F) (x y z : ℕ) :
    aColG W E c1 m0 m1 beta x y z = aColG W' E' c1 m0 m1 beta x y z := by
  have hE' : ∀ s, E (s % 512) = E' (s % 512) := fun s ↦ hE _ (Nat.mod_lt _ (by norm_num))
  unfold aColG
  simp only [hW, hE']

theorem aFunctional_eqG (w p : List F) (m0 m1 beta : F) :
    aFunctional w p m0 m1 beta = (List.range 1600).map fun j ↦
      aColG (fun i ↦ w.getD i 0) (eqAtF p) (aC1 p) m0 m1 beta (j / 64 % 5) (j / 64 / 5) (j % 64) := by
  unfold aFunctional
  simp only [aCol_eq]

end Gen

/-! ## The functional on arrays -/

/-- The A-layer functional over a weight array, with the equality table of the nine challenges computed once. -/
def aFunArr (wA : Array FE2) (p : List FE2) (m0 m1 beta : FE2) : List FE2 :=
  let eA := eqKernelAFB p
  (List.range 1600).map fun j ↦
    aColG (fun i ↦ wA.getD i 0) (fun s ↦ eA.getD s 0) (eA.getD 448 0) m0 m1 beta (j / 64 % 5) (j / 64 / 5) (j % 64)

theorem eqTab_dec (p : List FE2) (hp : p.length = 9) {s : ℕ} (hs : s < 512) :
    FE2.toE2 ((eqKernelAFB p).getD s 0) = eqAtF (p.map FE2.toE2) s := by
  rw [eqKernelAFB_eq, eqKernelAF_getD, hp, if_pos (by norm_num; omega), toE2_eqAtF]

theorem aFunArr_dec (wA : Array FE2) (p : List FE2) (hp : p.length = 9) (m0 m1 beta : FE2) :
    (aFunArr wA p m0 m1 beta).map FE2.toE2 =
      aFunctional (wA.toList.map FE2.toE2) (p.map FE2.toE2) m0.toE2 m1.toE2 beta.toE2 := by
  rw [aFunctional_eqG]
  unfold aFunArr
  rw [List.map_map]
  refine List.map_congr_left fun j _ ↦ ?_
  simp only [Function.comp_apply]
  rw [← coe_tE, map_aColG]
  have hc1 : tE ((eqKernelAFB p).getD 448 0) = aC1 (p.map FE2.toE2) := eqTab_dec p hp (by norm_num)
  rw [hc1]
  refine aColG_congr (fun i ↦ ?_) (fun s hs ↦ eqTab_dec p hp hs) _ _ _ _ _ _ _
  rw [coe_tE, arr_getD_toList, toE2_getD]

/-- The materialized weights of a claim decode to its weights. -/
theorem arrB_dec (W : WRep) : W.arrB.toList.map FE2.toE2 = W.dec := by
  have h := congrArg KClaim.weights (toKF_dec ⟨0, [], [], W⟩)
  rw [WRep.arrB_eq]
  simpa only [toKF, KClaimF.dec, LClaim.dec] using h

/-! ## The pivots -/

/-- Fast `positionCarry`: `E(3)` (`m₀, m₁, k`), `β` (`G(3)`); the next claim with materialized weights, and `k`. -/
def fPositionCarry (W : WRep) (p point : List FE2) (v : FE2) : VF (LClaim × FE2) :=
  VF.bind (fE2Reads 3) fun m =>
  VF.bind (fE2Sample gC4) fun beta =>
  VF.pure (⟨v + m.getD 2 0 + beta * (m.getD 0 0 + beta * (m.getD 1 0 - eqAtF p 448)), [], point,
    .mat (linearTransposeF (aFunArr W.arrB p (m.getD 0 0) (m.getD 1 0) beta)).toArray⟩, m.getD 2 0)

theorem tw_positionCarry (W : WRep) (p point : List FE2) (hp : p.length = 9) (v : FE2) :
    TwinF tailRD (positionCarry W.dec (p.map FE2.toE2) (point.map FE2.toE2) (FE2.toE2 v))
      (fPositionCarry W p point v) := by
  unfold positionCarry positionPivot fPositionCarry
  simp only [bind_assoc, pure_bind]
  refine tw_bind (tw_e2Reads 3) fun m => tw_bind (tw_e2Sample gC4) fun beta => tw_pure ?_
  simp only [tailRD, LClaim.dec, WRep.dec, List.toList_toArray, ← coe_tE, map_linearTransposeF, List.map_nil]
  simp only [coe_tE, aFunArr_dec W.arrB p hp, arrB_dec, toE2_add', toE2_mul', FE2.toE2_sub, toE2_getD,
    toE2_eqAtF, aC1]
  try rfl

/-- Fast `positionTail`: `E(2)` (`m₀, m₁`), `β` (`G(3)`); the next claim with materialized weights. -/
def fPositionTail (W : WRep) (p point : List FE2) (v : FE2) : VF LClaim :=
  VF.bind (fE2Reads 2) fun m =>
  VF.bind (fE2Sample gC4) fun beta =>
  VF.pure ⟨v + beta * (m.getD 0 0 + beta * (m.getD 1 0 - eqAtF p 448)), [], point,
    .mat (linearTransposeF (aFunArr W.arrB p (m.getD 0 0) (m.getD 1 0) beta)).toArray⟩

theorem tw_positionTail (W : WRep) (p point : List FE2) (hp : p.length = 9) (v : FE2) :
    TwinF LClaim.dec (positionTail W.dec (p.map FE2.toE2) (point.map FE2.toE2) (FE2.toE2 v))
      (fPositionTail W p point v) := by
  unfold positionTail positionPivot fPositionTail
  refine tw_bind (tw_e2Reads 2) fun m => tw_bind (tw_e2Sample gC4) fun beta => tw_pure ?_
  simp only [LClaim.dec, WRep.dec, List.toList_toArray, ← coe_tE, map_linearTransposeF, List.map_nil]
  simp only [coe_tE, aFunArr_dec W.arrB p hp, arrB_dec, toE2_add', toE2_mul', FE2.toE2_sub, toE2_getD,
    toE2_eqAtF, aC1]
  try rfl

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

/-- The decoding of a boundary program's value: the claim, a point, a scalar. -/
def aeD (r : FE2 × List FE2 × FE2) : E2 × List E2 × E2 := (FE2.toE2 r.1, r.2.1.map FE2.toE2, FE2.toE2 r.2.2)

/-- Fast `treeEndW`. -/
def fTreeEndW (m : FE2) (z s : List FE2) (V : FE2) : VF (FE2 × List FE2 × FE2) :=
  match fWarp z s with
  | none => fun _ _ => none
  | some (scale, u) =>
    VF.bind (fE2Reads 2) fun t => VF.bind (fE2Sample gC1) fun ρ' => VF.bind (fE2Sample gC1) fun σ =>
    VF.pure (V + m * (scale * (t.getD 0 0 * t.getD 1 0)) + σ * ((1 + ρ') * t.getD 0 0 + ρ' * t.getD 1 0),
      u ++ [ρ'], σ)

theorem tw_failR {α β : Type} {R : ByteArray → β → α → Prop} :
    Twin R (VerifierProgram.fail : VerifierProgram α) (fun _ _ => none) := by
  intro π tr
  rw [replayP_fail]
  exact Option.Rel.none

theorem tw_fail {α β : Type} {d : β → α} : TwinF d (VerifierProgram.fail : VerifierProgram α) (fun _ _ => none) :=
  tw_failR

theorem tw_treeEndW (m : FE2) (z s : List FE2) (V : FE2) :
    TwinF aeD (WeightedFamily.treeEndW (FE2.toE2 m) (z.map FE2.toE2) (s.map FE2.toE2) (FE2.toE2 V))
      (fTreeEndW m z s V) := by
  unfold WeightedFamily.treeEndW fTreeEndW
  rw [fWarp_dec]
  cases fWarp z s with
  | none => exact tw_fail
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
  | none => exact tw_fail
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

theorem tw_positionCarryE (W : WRep) (p point : List FE2) (hp : p.length = 9) (v : FE2) (wE pE pointE : List E2)
    (vE : E2) (hw : wE = W.dec) (hpE : pE = p.map FE2.toE2) (hpt : pointE = point.map FE2.toE2)
    (hv : vE = FE2.toE2 v) :
    TwinF tailRD (positionCarry wE pE pointE vE) (fPositionCarry W p point v) := by
  subst hw hpE hpt hv
  exact tw_positionCarry W p point hp v

theorem tw_positionTailE (W : WRep) (p point : List FE2) (hp : p.length = 9) (v : FE2) (wE pE pointE : List E2)
    (vE : E2) (hw : wE = W.dec) (hpE : pE = p.map FE2.toE2) (hpt : pointE = point.map FE2.toE2)
    (hv : vE = FE2.toE2 v) :
    TwinF LClaim.dec (positionTail wE pE pointE vE) (fPositionTail W p point v) := by
  subst hw hpE hpt hv
  exact tw_positionTail W p point hp v

end Lvm6.KBB.Six.Fast
