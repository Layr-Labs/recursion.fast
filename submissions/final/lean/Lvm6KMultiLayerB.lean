-- Unpacked multi-segment (D = 3, S = 8, packBits = 0) Keccak GKR layer program and doom-calculus spec
-- for Shape B with the A-layer (v1) on all 3 layers: `h + 3` instance rounds, 9 plain position rounds of degree 2
-- on `Σ_h Ã_h B̃_h` (`Lvm6KALayer`), then the pivot `E(2) G(2)`. R7: the typed zerocheck and wiring ride the rounds.
import Lvm6KALayer
import Lvm6Params17B
import Lvm6RideFam

/-!
# The A-layer program and its spec (`Lvm6KMultiLayerB`)

One layer of shape B's sponge (`DESIGN-alayer-B.md` Revision 2, §2a):

1. `iota` and the `h + 3` instance rounds (`packRoundsN`, unchanged), binding the instance point `c`;
2. 9 plain rounds of degree 2 (`sumcheckE2 gC2 · 3`: `g₀`, `g₂` read, `g₁ = claim − g₂` derived) on the family
   `FXA` of the two 512-slot table pairs `(aTabA, aTabB)` of the layer's weights at `t_j = ShatB T h j c`, binding
   `p`;
3. the pivot `layerTailA`: `m₀, m₁` read (the claimed `Ã₀(p)`, `Ã₁(p)`), `β` drawn (`gC2`), and the next claim
   `v + β (m₀ + β (m₁ − c₁))` at `c` with the weights `L^T(aFunctional w p m₀ m₁ β)`.

There is no check: a false terminal claim `v ≠ Ã₀B̃₀ + Ã₁B̃₁` survives only at a root of the nonzero quadratic in `β`
(`aPivot_ne`, `quad_escapeG`), so every position round and the pivot cost `errG gC2 2` (`groups_alayer`: ledger rows 3
and 4 of `Params17B.groups`). No division and no branch on a field value.

## The typed riders (R7)

The typed phase's two sumchecks (the zerocheck of the relation table on `h + 3 + 5` bits, then the wiring on `rideY`
bits) run inside rounds the three layers run anyway (`layersR`). The idea of riding typed sumchecks on GKR layer rounds
is the leader's R7 (this entry's notes credit it); the schedule and every statement here are this entry's own.

* **Layer 0** (`layerA`, program unchanged): its `h + 3` instance challenges are the zerocheck's first coordinates
  (they are the next claim's point). Its spec carries "the table is zero part-way" (`layerSpecAZ`): a candidate is
  charged once a challenge, for its round message if that is wrong, else for the zero test (`packGNSpecA`).
* **Layer 1** (`layerR`): `rideStart` draws the zerocheck's last five coordinates `τ′` and a join `μ`; the instance
  rounds run on host `+ μ·`zerocheck (two equality families at one point, `eqFamilyF_add`); five position rounds of
  degree 3 finish the zerocheck (`eqFamilyF_tail`); `rideTurn` reads the three column values, draws `γ` and a join
  `ρ`, takes the zerocheck's end off the running value and adds `ρ·`(the wiring's start); four position rounds of
  degree 2 start the wiring; the pivot.
* **Layer 2** (`layerAP`: `layerA`, returning its position point): the wiring's running claim crosses the pivot and
  the instance rounds as a value added per candidate (`ClaimTrueK`, `tailSpecAK`, `eqFamilyF_const`), then rides the
  9 position rounds. The last 8 rounds ride the input end's slot rounds (`Lvm6KMultiSpongeB`).

**Both joins are necessary.** Without `μ` a prover moves layer 0's end value by the zerocheck's (then known) value at
the first coordinates through layer 0's last position message (`g + e` for `g`: `g(0) + g(1)` is unchanged in
characteristic two), and a relation table that does not depend on the last five bits makes host `+` zerocheck a true
claim for every `τ′`. Without `ρ` a prover sends `A + D/(1 + μ·eq(τ′, p)·B)` for `A`, `D` the running value's error:
the error is absorbed for every `γ`, because the coefficient of `γ⁰` in `A + γB + γ²C` carries no randomness. Neither
join may be dropped or replaced by a power of another challenge without a new soundness argument.

`layerSpecAK` is the host-agnostic layer statement (a rider family over the layer's challenges and an alive predicate
on the instance challenges); `rideStartSpec` and `rideTurnSpec` are host-agnostic too.
-/

set_option autoImplicit false

namespace Lvm6.KBB

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (States)
open Lvm.E2V Lvm.E2T Lvm6.KPack
open Lvm.ASM (εS)
open Finset
open scoped ENNReal

/-! ## The riders as the sponge layers see them -/

/-- The zerocheck's summand from its three column values: `A·B + C`. -/
def rideFin (v : List E2) : E2 := v.getD 0 0 * v.getD 1 0 + v.getD 2 0

/-- The wiring's start claim from the three column values: `A + γ·B + γ²·C`. -/
def rideBatch (γ : E2) (v : List E2) : E2 := v.getD 0 0 + γ * v.getD 1 0 + γ ^ 2 * v.getD 2 0

/-- The wiring's variables: 4 rounds on layer 1, 9 on layer 2, 8 on the slot rounds. -/
abbrev rideY : ℕ := 21

/-- **The typed riders of a candidate**, as the sponge layers see them: a table `δ` on `nx` bits that must vanish
(the zerocheck), its summand `G = A·B + C` of three column values `V3`, and the wiring's summand `W` at a batching
scalar `γ` and a zerocheck point `rx`, whose cube sum is the batch of the three values at `rx`. -/
structure TyRide (β : Type) (nx : ℕ) where
  /-- The table the zerocheck proves zero on the cube of `nx` bits. -/
  δ : β → ℕ → E2
  /-- The zerocheck's summand at a point of `nx` coordinates. -/
  G : β → List E2 → E2
  /-- The three column values at a point of `nx` coordinates. -/
  V3 : β → List E2 → List E2
  /-- The wiring's summand at `γ`, the zerocheck's point and a point of `rideY` coordinates. -/
  W : β → E2 → List E2 → List E2 → E2
  lenV : ∀ q pt, (V3 q pt).length = 3
  polyG : ∀ q pre post, PolyLEF 2 fun x ↦ G q (pre ++ x :: post)
  cubeG : ∀ q u, u < 2 ^ nx → G q (bitsF u nx) = δ q u
  finG : ∀ q pt, G q pt = rideFin (V3 q pt)
  polyW : ∀ q γ rx pre post, PolyLEF 2 fun x ↦ W q γ rx (pre ++ x :: post)
  cubeW : ∀ q γ rx, rx.length = nx → tCubeSumF rideY (W q γ rx) [] = rideBatch γ (V3 q rx)

/-- What the riders carry from layer to layer. -/
structure RideSt where
  /-- The zerocheck's point (`h + 3` instance challenges of the layer, then 5 position challenges). -/
  rx : List E2
  /-- The wiring's batching scalar. -/
  γ : E2
  /-- The wiring's join scalar. -/
  ρ : E2
  /-- The wiring's challenges so far. -/
  ry : List E2

/-- What the riders hand to the typed phase. -/
structure RideOut where
  /-- The zerocheck's point. -/
  rx : List E2
  /-- The wiring's batching scalar. -/
  γ : E2
  /-- The wiring's point (`rideY` coordinates). -/
  ry : List E2
  /-- The wiring's claimed end value. -/
  fin : E2

/-- The riders' carried value on a candidate: `ρ` times the wiring's cube sum past the challenges so far. -/
def TyRide.carry {β : Type} {nx : ℕ} (ride : TyRide β nx) (q : β) (s : RideSt) : E2 :=
  s.ρ * tCubeSumF rideY (ride.W q s.γ s.rx) s.ry

/-- The wiring's end claim is true of a candidate. -/
def TyRide.EndTrue {β : Type} {nx : ℕ} (ride : TyRide β nx) (q : β) (o : RideOut) : Prop :=
  o.fin = ride.W q o.γ o.rx o.ry

/-- A rider on one bit that proves nothing by itself: the three column values are the constants `1, 1, 0`, so the
table is `δ = 1` on the cube, the zerocheck's summand is `G = 1·1 + 0 = 1`, and the wiring's summand is
`W = (1 + γ)·eq(pt, 0)`, whose cube sum is the batch `1 + γ·1 + γ²·0`. -/
noncomputable def tyRideOne : TyRide Unit 1 where
  δ _ _ := 1
  G _ _ := 1
  V3 _ _ := [1, 1, 0]
  W _ γ _ pt := (1 + γ) * eqAtF pt 0
  lenV _ _ := rfl
  polyG _ _ _ := ⟨1, by simp, fun _ ↦ by simp⟩
  cubeG _ _ _ := rfl
  finG _ _ := by simp [rideFin]
  polyW _ γ _ pre post := by
    obtain ⟨P, hP, h⟩ := polyLEF_eqAtF pre post 0
    exact ⟨Polynomial.C (1 + γ) * P, (Polynomial.natDegree_C_mul_le _ _).trans (hP.trans (by norm_num)),
      fun x ↦ by simp [h x]⟩
  cubeW _ γ _ _ := by
    rw [tCubeSumF_nil, ← Finset.mul_sum,
      Finset.sum_congr rfl fun u hu ↦ eqAtF_bitsF_lt (F := E2) (Finset.mem_range.1 hu) (by norm_num)]
    simp [rideBatch]

/-- **Control of `TyRide`**: the structure does not force its table to vanish, nor its summands. `tyRideOne` is a
rider whose table is `1` at both cube points, with `G ≠ 0` and `W ≠ 0`: a `TyRide` states how the riders' sums are
formed, and only the zerocheck's rounds (`ZeroAliveF` in `layerSpecAZ`) say that `δ = 0`. (The positive inhabitant
with a relation's table is `PhB.rideQ2`.) -/
theorem tyRide_ctl :
    (∀ u < 2, tyRideOne.δ () u ≠ 0) ∧ tyRideOne.G () [0] ≠ 0 ∧ tyRideOne.W () 0 [] [] ≠ 0 ∧
      ¬ ∀ ride : TyRide Unit 1, ∀ u < 2, ride.δ () u = 0 := by
  refine ⟨fun _ _ ↦ one_ne_zero, one_ne_zero, by simp [tyRideOne], fun h ↦ ?_⟩
  exact one_ne_zero (h tyRideOne 0 (by norm_num))

/-- A claim true up to the riders' carried value `k`. -/
def ClaimTrueK (st : States) (h : ℕ) (c : KClaim E2) (k : E2) : Prop :=
  c.value = claimSumB st h c.point c.weights + k

/-- Positive control of `ClaimTrueK`: at no carried value it is `ClaimTrueB`. -/
theorem claimTrueK_zero (st : States) (h : ℕ) (c : KClaim E2) : ClaimTrueK st h c 0 ↔ ClaimTrueB st h c := by
  rw [ClaimTrueK, add_zero, ClaimTrueB]

/-- Negative control of `ClaimTrueK`: a claim true up to `1` is not true. -/
theorem claimTrueK_ne (st : States) (h : ℕ) (c : KClaim E2) (hk : ClaimTrueK st h c 1) : ¬ ClaimTrueB st h c := by
  intro hb
  rw [ClaimTrueK, ← show c.value = claimSumB st h c.point c.weights from hb] at hk
  exact one_ne_zero (left_eq_add.1 hk)

theorem claimTrueK_round (I : ℕ → ℕ → KeccakState) {d : ℕ} (hd : d < 3) (h : ℕ) (c : KClaim E2) (k : E2) :
    ClaimTrueK (statesOfB I d) h c k ↔ ClaimTrueK (afterRoundB (statesOfB I (d + 1)) d) h c k := by
  unfold ClaimTrueK
  rw [claimSumB_congr h (fun m x j hm hj ↦ statesOfB_round I hd m x j hm hj)]

/-- `claimTrueB_of_iota` up to a carried value. -/
theorem claimTrueK_of_iota (T : States) (step h : ℕ) (claim : KClaim E2) (k : E2)
    (hpt : claim.point.length = h + 3)
    (hv : claim.value + iotaSB h step claim = FPB T h claim.weights claim.point [] + k) :
    ClaimTrueK (afterRoundB T step) h claim k := by
  have hk := CharTwo.add_self_eq_zero k
  have hb : ClaimTrueB (afterRoundB T step) h { claim with value := claim.value + k } :=
    claimTrueB_of_iota T step h { claim with value := claim.value + k } hpt (by
      show claim.value + k + iotaSB h step claim = FPB T h claim.weights claim.point []
      linear_combination hv + hk)
  have hb' : claim.value + k = claimSumB (afterRoundB T step) h claim.point claim.weights := hb
  rw [ClaimTrueK]
  linear_combination hb' - hk

/-! ## Programs -/

/-- **The A-layer's pivot** (`E(2) G(2)`): reads `m₀, m₁`, draws `β` (`gC2`), and emits the next claim
`v + β (m₀ + β (m₁ − c₁))` at `point` with weights `L^T(aFunctional w p m₀ m₁ β)` (`c₁ = aC1 p`). -/
def layerTailA (w p point : List E2) (v : E2) : VerifierProgram (KClaim E2) :=
  e2Reads 2 >>= fun m ↦
  e2Sample gC2 >>= fun beta ↦
  pure ⟨v + beta * (m.getD 0 0 + beta * (m.getD 1 0 - aC1 p)), [], point,
    linearTransposeF (aFunctional w p (m.getD 0 0) (m.getD 1 0) beta)⟩

/-- **One A-layer** (`step`): `iota`, `h + 3` instance rounds, 9 plain position rounds of degree 2 (`gC2`),
the pivot. -/
def layerA (h step : ℕ) (claim : KClaim E2) : VerifierProgram (KClaim E2) :=
  packRoundsN gC3 claim.point (claim.value + iotaSB h step claim) >>= fun vp ↦
  sumcheckE2 gC2 vp.1 3 (List.replicate 9 none) >>= fun lv ↦
  layerTailA claim.weights lv.1 vp.2 lv.2

/-- `layerA`, returning the position point too. -/
def layerAP (h step : ℕ) (claim : KClaim E2) : VerifierProgram (KClaim E2 × List E2) :=
  packRoundsN gC3 claim.point (claim.value + iotaSB h step claim) >>= fun vp ↦
  sumcheckE2 gC2 vp.1 3 (List.replicate 9 none) >>= fun lv ↦
  layerTailA claim.weights lv.1 vp.2 lv.2 >>= fun c ↦ pure (c, lv.1)

theorem layerA_eq (h step : ℕ) (claim : KClaim E2) :
    layerA h step claim = layerAP h step claim >>= fun o ↦ pure o.1 := by
  have hRetBind : ∀ {α β : Type} (a : α) (f : α → VerifierProgram β),
      VerifierProgram.bind (.ret a) f = f a := fun _ _ ↦ rfl
  simp only [layerA, layerAP, layerTailA, Bind.bind, Pure.pure, VerifierProgram.bind_assoc, hRetBind]

/-- **The riders' start** (`5 × G(1)`, `G(1)`): the zerocheck's last five coordinates `τ′`, then the join `μ`. -/
def rideStart : VerifierProgram (List E2 × E2) :=
  e2Samples gC1 5 >>= fun τ ↦ e2Sample gC1 >>= fun μ ↦ pure (τ, μ)

/-- **The zerocheck's end and the wiring's start** (`E(3) G(2) G(1)`): reads `A, B, C`, draws `γ` and the join `ρ`,
takes the zerocheck's term `μ·eq(τ′, p)·(A·B + C)` off the running value and adds `ρ·(A + γB + γ²C)`. The join `ρ` is
what stops a wrong `A` from absorbing the running value's error (the coefficient of `γ⁰` in the batch carries no
randomness): it is necessary, and so is `μ` (module docstring). -/
def rideTurn (τ : List E2) (μ : E2) (p : List E2) (v : E2) : VerifierProgram (E2 × E2 × E2) :=
  e2Reads 3 >>= fun abc ↦ e2Sample gC2 >>= fun γ ↦ e2Sample gC1 >>= fun ρ ↦
    pure (γ, ρ, v + μ * (eqEvalF τ p * rideFin abc) + ρ * rideBatch γ abc)

/-- **The A-layer that hosts the riders' start**: `rideStart`, the `h + 3` instance rounds (the zerocheck rides them
at the claim's point), 5 position rounds of degree 3 (`gC3`, the zerocheck's last five), `rideTurn`, 4 position rounds
of degree 2 (the wiring's first four), the pivot. -/
def layerR (h step : ℕ) (claim : KClaim E2) : VerifierProgram (KClaim E2 × RideSt) :=
  rideStart >>= fun tm ↦
  packRoundsN gC3 claim.point (claim.value + iotaSB h step claim) >>= fun vp ↦
  sumcheckE2 gC3 vp.1 4 (List.replicate 5 none) >>= fun l5 ↦
  rideTurn tm.1 tm.2 l5.1 l5.2 >>= fun t ↦
  sumcheckE2 gC2 t.2.2 3 (List.replicate 4 none) >>= fun l4 ↦
  layerTailA claim.weights (l5.1 ++ l4.1) vp.2 l4.2 >>= fun c ↦
  pure (c, ⟨vp.2 ++ l5.1, t.1, t.2.1, l4.1⟩)

/-- **The three A-layers with the riders**: layer 0 binds the zerocheck's first `h + 3` coordinates (its instance
challenges), layer 1 hosts the zerocheck and the wiring's first 4 rounds, layer 2 the wiring's next 9. -/
def layersR (h : ℕ) (claim : KClaim E2) : VerifierProgram (KClaim E2 × RideSt) :=
  layerA h 0 claim >>= fun c1 ↦
  layerR h 1 c1 >>= fun cr ↦
  layerAP h 2 cr.1 >>= fun c3 ↦ pure (c3.1, { cr.2 with ry := cr.2.ry ++ c3.2 })

/-! ## Specs -/

variable {β : Type} {C : List Ev → Set β} [Finite β]

open Classical in
/-- The pivot's spec with a carried value `k`: from a doomed terminal claim `v = Σ_h Ã_h(p) B̃_h(p) + k` (the tables
of `w` at `t_j = ShatB (Tq q) h j point`) to a doomed next claim, true up to `k`, on `Tq q` at `point`; `β` escapes
at `errG gC2 2`. The carried value is fixed before `m₀, m₁, β` and is not scaled by `β`, so the pivot's quadratic
argument runs on `v + k`. -/
noncomputable def tailSpecAK (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Tq : β → States) (h : ℕ) (w p point : List E2) (hpoint : point.length = h + 3) (v : E2) (k : β → E2) :
    Spec (layerTailA w p point v)
      (Doomed C (fun q ↦ v = aSumPair (aTabA fun j ↦ ShatB (Tq q) h j point)
        (aTabB w fun j ↦ ShatB (Tq q) h j point) p + k q ∧ R q))
      (fun c hh ↦ ClaimShapeB h c ∧ c.point = point ∧
        Doomed C (fun q ↦ ClaimTrueK (Tq q) h c (k q) ∧ R q) hh) εS 0 0 :=
  (e2ReadsSpec (T := 0) hst _ zero_le 1).bind' fun m ↦
    ((doomE2SampleSpec (εmax := εS) (T := 0) hst hcard _
      (fun beta q ↦ v + beta * (m.getD 0 0 + beta * (m.getD 1 0 - aC1 p)) =
        claimSumB (Tq q) h point (linearTransposeF (aFunctional w p (m.getD 0 0) (m.getD 1 0) beta)) + k q ∧
          R q)
      (errG gC2 2)
      (fun q hq ↦ by
        by_cases hR : R q
        · have hk := CharTwo.add_self_eq_zero (k q)
          have hv : v + k q ≠ aMle (aTabA fun j ↦ ShatB (Tq q) h j point) 0 p *
                aMle (aTabB w fun j ↦ ShatB (Tq q) h j point) 0 p +
              aMle (aTabA fun j ↦ ShatB (Tq q) h j point) 1 p *
                aMle (aTabB w fun j ↦ ShatB (Tq q) h j point) 1 p := fun he ↦
            hq ⟨by
              rw [aSumPair, Finset.sum_range_succ, Finset.sum_range_one]
              linear_combination he - hk, hR⟩
          refine (avgE_mono fun b ↦ indE_mono fun hb ↦ ⟨hb.1, ?_⟩).trans
            (quad_escapeG (by norm_num) (aPivot_ne (m0 := m.getD 0 0) (m1 := m.getD 1 0) (c := aC1 p) hv))
          have he := hb.2.1
          rw [aFun_claimSumB] at he
          linear_combination he + hk
        · exact (avgE_mono fun beta ↦ indE_mono (q := False) fun heq ↦ hR heq.2.2).trans
            ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)) errG_c2).mono
      (fun _ (hd : m.length = 1 + 1 ∧ Doomed C _ _) ↦ hd.2) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind'
      fun beta ↦
    (Spec.ret (Post := fun c hh ↦ ClaimShapeB h c ∧ c.point = point ∧
          Doomed C (fun q ↦ ClaimTrueK (Tq q) h c (k q) ∧ R q) hh)
        (⟨v + beta * (m.getD 0 0 + beta * (m.getD 1 0 - aC1 p)), [], point,
          linearTransposeF (aFunctional w p (m.getD 0 0) (m.getD 1 0) beta)⟩ : KClaim E2)).mono
      (fun _ hd ↦ ⟨⟨hpoint, linearTransposeF_length _⟩, rfl, Doomed.mono hd fun q hq ↦ hq⟩)
      (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl

open Classical in
/-- **One A-layer under riders**: `Kf` is the riders' family over the layer's `h + 3 + 9` challenges (an equality
family at the claim's point on the instance rounds, a plain family of degree 2 on the position rounds), `A` a
predicate of the instance challenges that each one escapes at `errG gC3 3` at most. Instance rounds at `errG gC3 3`,
position rounds and the pivot at `errG gC2 2`. -/
noncomputable def layerSpecAK (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Tq : β → States) (step h : ℕ) (claim : KClaim E2) (hshape : ClaimShapeB h claim)
    (Kf : β → List E2 → E2) (hKe : EqFamilyF Kf claim.point 3)
    (hKp : ∀ pt, pt.length = h + 3 → PlainFamilyF (fun q acc ↦ Kf q (pt ++ acc)) 2 9)
    (A : List E2 → β → Prop)
    (hA : ∀ acc q, ¬ A acc q → avgE (fun c ↦ indE (powOK gC3 c ∧ A (acc ++ [e2OfE c]) q)) ≤ errG gC3 3) :
    Spec (layerAP h step claim)
      (Doomed C (fun q ↦ ClaimTrueK (afterRoundB (Tq q) step) h claim (Kf q []) ∧ A [] q ∧ R q))
      (fun out hh ↦ ClaimShapeB h out.1 ∧ out.2.length = 9 ∧
        Doomed C (fun q ↦ ClaimTrueK (Tq q) h out.1 (Kf q (out.1.point ++ out.2)) ∧ A out.1.point q ∧ R q) hh)
      εS 0 0 :=
  ((packGNSpecA (T := 0) hst hcard R
    (eqFamilyF_add
      (EqFamilyF.mono (FPB_eqFamily h claim.weights Tq claim.point hshape.1) (by norm_num : 2 ≤ 3)) hKe)
    (by norm_num) (g := gC3) (by norm_num) A hA errG_c3 claim.point []
    (claim.value + iotaSB h step claim) rfl).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv, hAq, hR⟩ ↦
      ⟨claimTrueK_of_iota (Tq q) step h claim _ hshape.1 hv, hAq, hR⟩)
    (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun res ↦
  if hres : res.2.length = h + 3 then
    ((sumcheckGSpec (T := 0) hst hcard (fun q ↦ A res.2 q ∧ R q)
      (plainFamilyF_add
        (FXA_plain (fun q ↦ aTabA fun j ↦ ShatB (Tq q) h j res.2)
          (fun q ↦ aTabB claim.weights fun j ↦ ShatB (Tq q) h j res.2)) (hKp res.2 hres)) (count := 3)
      (by norm_num) (by norm_num) (g := gC2) (by norm_num) errG_c2 9 [] res.1 (by simp)).mono
      (fun _ (hd : res.2.length = claim.point.length ∧ Doomed C _ _) ↦ Doomed.mono hd.2
        fun q ⟨hv, hAq, hR⟩ ↦ ⟨by
          rw [hv, FXA_nil_gtB, List.append_nil, List.nil_append, FPB_full _ _ _ _ _ hshape.1 hres], hAq, hR⟩)
      (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun res2 ↦
    if hres2 : res2.1.length = 9 then
      ((tailSpecAK hst hcard (fun q ↦ A res.2 q ∧ R q) Tq h claim.weights res2.1 res.2 hres res2.2
          (fun q ↦ Kf q (res.2 ++ res2.1))).mono
        (fun _ (hd : res2.1.length = 9 ∧ Doomed C _ _) ↦ Doomed.mono hd.2 fun q ⟨hv, hR⟩ ↦
          ⟨by rw [hv, List.nil_append, FXA_full _ _ hres2], hR⟩)
        (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun c ↦
      (Spec.ret (Post := fun (out : KClaim E2 × List E2) hh ↦ ClaimShapeB h out.1 ∧ out.2.length = 9 ∧
          Doomed C (fun q ↦ ClaimTrueK (Tq q) h out.1 (Kf q (out.1.point ++ out.2)) ∧ A out.1.point q ∧ R q) hh)
        (c, res2.1)).mono
        (fun _ hd ↦ ⟨hd.1, hres2, by
          have hd2 := hd.2.2
          rw [← hd.2.1] at hd2
          exact hd2⟩)
        (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hh ↦ hres2 hh.1) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hh ↦ hres (hh.1.trans hshape.1)) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl

open Classical in
/-- **One A-layer's spec** (no rider): from a doomed claim on the states after the layer's round to a doomed claim on
the states before it. `layerSpecAK` at the zero family and the trivial predicate. -/
noncomputable def layerSpecA (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Tq : β → States) (step h : ℕ) (claim : KClaim E2) (hshape : ClaimShapeB h claim) :
    Spec (layerA h step claim)
      (Doomed C (fun q ↦ ClaimTrueB (afterRoundB (Tq q) step) h claim ∧ R q))
      (fun c hh ↦ ClaimShapeB h c ∧ Doomed C (fun q ↦ ClaimTrueB (Tq q) h c ∧ R q) hh) εS 0 0 :=
  Spec.congr (layerA_eq h step claim).symm <|
  ((layerSpecAK hst hcard R Tq step h claim hshape (fun _ _ ↦ 0) (eqFamilyF_const (fun _ ↦ 0) _ 3)
      (fun _ _ ↦ plainFamilyF_zero 2 9) (fun _ _ ↦ True) (fun _ _ hn ↦ absurd trivial hn)).mono
    (fun _ hd ↦ Doomed.mono hd fun _ ⟨hc, _, hR⟩ ↦ ⟨(claimTrueK_zero _ _ _).1 hc, hR⟩)
    (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun out ↦
  (Spec.ret out.1).mono
    (fun _ hd ↦ ⟨hd.1, Doomed.mono hd.2.2 fun _ ⟨hc, hR⟩ ↦ ⟨(claimTrueK_zero _ _ _).2 hc, trivial, hR⟩⟩)
    (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl

open Classical in
/-- **Layer 0 under the zero test**: `layerA`'s spec, carrying "the table is zero part-way at the instance
challenges", which become the next claim's point. A candidate whose round message is right is charged for the zero
test's coordinate (`errG gC3 1 ≤ errG gC3 3`), one whose message is wrong for the message: never for both. -/
noncomputable def layerSpecAZ (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Tq : β → States) (step h : ℕ) (claim : KClaim E2) (hshape : ClaimShapeB h claim)
    (δ : β → ℕ → E2) (n : ℕ) (hn : h + 3 ≤ n) :
    Spec (layerA h step claim)
      (Doomed C (fun q ↦ ClaimTrueB (afterRoundB (Tq q) step) h claim ∧ ZeroOnF (δ q) [] n ∧ R q))
      (fun c hh ↦ ClaimShapeB h c ∧
        Doomed C (fun q ↦ ClaimTrueB (Tq q) h c ∧ ZeroOnF (δ q) c.point n ∧ R q) hh) εS 0 0 :=
  Spec.congr (layerA_eq h step claim).symm <|
  ((layerSpecAK hst hcard R Tq step h claim hshape (fun _ _ ↦ 0) (eqFamilyF_const (fun _ ↦ 0) _ 3)
      (fun _ _ ↦ plainFamilyF_zero 2 9) (ZeroAliveF δ (fun _ ↦ True) n)
      (fun acc q hq ↦ (zeroAliveG_escape (by norm_num) δ _ n acc q hq).trans
        (errG_mono gC3 (by norm_num)))).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hc, hz, hR⟩ ↦ ⟨(claimTrueK_zero _ _ _).1 hc, hz.2.1, hR⟩)
    (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun out ↦
  (Spec.ret out.1).mono
    (fun _ hd ↦ ⟨hd.1, Doomed.mono hd.2.2 fun q ⟨hc, hz, hR⟩ ↦
      ⟨(claimTrueK_zero _ _ _).2 hc, ⟨by rw [hd.1.1]; exact hn, hz, trivial⟩, hR⟩⟩)
    (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl

open Classical in
/-- **The riders' start, on any host**: `τ′` ends the zero test of `δ` on `n` bits begun at `pre` (5 coordinates,
`errG gC1 1` each); then `μ` joins the host's error `a` and the zerocheck's sum of `G` at the full point: if `a ≠ 0`
or the table does not vanish, `a + μ·Z = 0` at one `μ` at most (`errG gC1 1`). -/
noncomputable def rideStartSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (δ : β → ℕ → E2) (G : β → List E2 → E2) (n : ℕ) (hG : ∀ q u, u < 2 ^ n → G q (bitsF u n) = δ q u)
    (pre : List E2) (hpre : pre.length + 5 = n) (a : β → E2) :
    Spec rideStart
      (Doomed C (fun q ↦ a q = 0 ∧ ZeroOnF (δ q) pre n ∧ R q))
      (fun tm hh ↦ tm.1.length = 5 ∧
        Doomed C (fun q ↦ a q + tm.2 * eqCubeSumF (pre ++ tm.1) n (G q) [] = 0 ∧ R q) hh) εS 0 0 :=
  ((zeroSpecE2From (T := 0) (εmax := εS) hst hcard (g := gC1) (by norm_num) δ (fun q ↦ a q = 0 ∧ R q)
      (n := n) (m := 4) pre (by omega) errG_c1).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hz, ha, hR⟩ ↦ ⟨ha, hz, hR⟩)
    (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun τ ↦
  if hτ : τ.length = 5 then
    ((doomE2SampleSpec (εmax := εS) (T := 0) hst hcard
      (fun q ↦ ZeroOnF (δ q) (pre ++ τ) n ∧ a q = 0 ∧ R q)
      (fun μ q ↦ a q + μ * eqCubeSumF (pre ++ τ) n (G q) [] = 0 ∧ R q) (errG gC1 1)
      (fun q hq ↦ by
        by_cases hR : R q
        · refine (avgE_mono fun c ↦ indE_mono fun hc ↦ ⟨hc.1, hc.2.1⟩).trans
            (joinG_escape (by norm_num) fun hz ↦ hq ⟨?_, hz.1, hR⟩)
          rw [zeroOnF_full _ (by rw [List.length_append, hτ]; exact hpre), ← hz.2, eqCubeSumF_nil]
          exact Finset.sum_congr rfl fun u hu ↦ by rw [hG q u (Finset.mem_range.1 hu)]
        · exact (avgE_mono fun c ↦ indE_mono (q := False) fun h ↦ hR h.2.2).trans
            ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)) errG_c1).mono
      (fun _ (hd : τ.length = 4 + 1 ∧ Doomed C _ _) ↦ hd.2) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind'
      fun μ ↦
    (Spec.ret (Post := fun (tm : List E2 × E2) hh ↦ tm.1.length = 5 ∧
        Doomed C (fun q ↦ a q + tm.2 * eqCubeSumF (pre ++ tm.1) n (G q) [] = 0 ∧ R q) hh) (τ, μ)).mono
      (fun _ hd ↦ ⟨hτ, hd⟩) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hh ↦ hτ hh.1) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl

open Classical in
/-- **The riders' turn, on any host** with end value `X`: from a doomed "the running value is the host's end plus
`μ·eq(τ′, p)·G(rx)`" to a doomed "the new running value is the host's end plus `ρ·`(the wiring's sum at `γ`)".
If the three values read are the candidate's, the doom persists for every `γ, ρ`. If not, their batches differ at
`γ` except at two roots (`errG gC2 2`), and then the running value's error and `ρ·`(the batches' difference) cancel
at one `ρ` at most (`errG gC1 1`). -/
noncomputable def rideTurnSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    {nx : ℕ} (ride : TyRide β nx) (τ : List E2) (μ : E2) (p : List E2) (v : E2) (rx : List E2)
    (hrx : rx.length = nx) (X : β → E2) :
    Spec (rideTurn τ μ p v)
      (Doomed C (fun q ↦ v = X q + μ * (eqEvalF τ p * ride.G q rx) ∧ R q))
      (fun t hh ↦ Doomed C (fun q ↦ t.2.2 = X q + t.2.1 * tCubeSumF rideY (ride.W q t.1 rx) [] ∧ R q) hh)
      εS 0 0 :=
  (e2ReadsSpec (T := 0) hst _ zero_le 2).bind' fun abc ↦
    ((doomE2SampleSpec (εmax := εS) (T := 0) hst hcard _
      (fun γ q ↦ (v + μ * (eqEvalF τ p * rideFin abc) + X q = 0 ∧
        rideBatch γ abc + rideBatch γ (ride.V3 q rx) = 0) ∧ R q)
      (errG gC2 2)
      (fun q hq ↦ by
        by_cases hR : R q
        · by_cases ht : abc.getD 0 0 = (ride.V3 q rx).getD 0 0 ∧ abc.getD 1 0 = (ride.V3 q rx).getD 1 0 ∧
              abc.getD 2 0 = (ride.V3 q rx).getD 2 0
          · refine (avgE_mono fun c ↦ indE_mono (q := False) fun hc ↦ hq ⟨?_, hR⟩).trans
              ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)
            have hD := hc.2.1.1
            have hk := CharTwo.add_self_eq_zero (X q + μ * (eqEvalF τ p * rideFin abc))
            rw [ride.finG, rideFin, ← ht.1, ← ht.2.1, ← ht.2.2]
            rw [rideFin] at hD hk
            linear_combination hD - hk
          · refine (avgE_mono fun c ↦ indE_mono fun hc ↦ ⟨hc.1, ?_⟩).trans
              (quad_escapeG (by norm_num) ht)
            have hb := CharTwo.add_eq_zero.1 hc.2.1.2
            rw [rideBatch, rideBatch] at hb
            linear_combination hb
        · exact (avgE_mono fun c ↦ indE_mono (q := False) fun h ↦ hR h.2.2).trans
            ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)) errG_c2).mono
      (fun _ (hd : abc.length = 2 + 1 ∧ Doomed C _ _) ↦ hd.2) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind'
      fun γ ↦
    (doomE2SampleSpec (εmax := εS) (T := 0) hst hcard _
      (fun ρ q ↦ v + μ * (eqEvalF τ p * rideFin abc) + ρ * rideBatch γ abc =
        X q + ρ * tCubeSumF rideY (ride.W q γ rx) [] ∧ R q)
      (errG gC1 1)
      (fun q hq ↦ by
        by_cases hR : R q
        · refine (avgE_mono fun c ↦ indE_mono fun hc ↦ ⟨hc.1, ?_⟩).trans
            (joinG_escape (a := v + μ * (eqEvalF τ p * rideFin abc) + X q)
              (z := rideBatch γ abc + rideBatch γ (ride.V3 q rx)) (by norm_num) fun hz ↦ hq ⟨hz, hR⟩)
          have he := hc.2.1
          rw [ride.cubeW q γ rx hrx] at he
          linear_combination he +
            CharTwo.add_self_eq_zero (X q + e2OfE c * rideBatch γ (ride.V3 q rx))
        · exact (avgE_mono fun c ↦ indE_mono (q := False) fun h ↦ hR h.2.2).trans
            ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)) errG_c1).bind' fun ρ ↦
    (Spec.ret (Post := fun (t : E2 × E2 × E2) hh ↦
        Doomed C (fun q ↦ t.2.2 = X q + t.2.1 * tCubeSumF rideY (ride.W q t.1 rx) [] ∧ R q) hh)
      (γ, ρ, v + μ * (eqEvalF τ p * rideFin abc) + ρ * rideBatch γ abc)).mono
      (fun _ hd ↦ hd) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl

open Classical in
/-- **The layer that hosts the riders' start**: from a doomed "claim true and the table zero part-way at the claim's
point" to a doomed claim true up to the wiring's carried value. -/
noncomputable def layerSpecR (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Tq : β → States) (step h : ℕ) (ride : TyRide β (h + 3 + 5)) (claim : KClaim E2)
    (hshape : ClaimShapeB h claim) :
    Spec (layerR h step claim)
      (Doomed C (fun q ↦ ClaimTrueB (afterRoundB (Tq q) step) h claim ∧
        ZeroOnF (ride.δ q) claim.point (h + 3 + 5) ∧ R q))
      (fun out hh ↦ ClaimShapeB h out.1 ∧ out.2.rx.length = h + 3 + 5 ∧ out.2.ry.length = 4 ∧
        Doomed C (fun q ↦ ClaimTrueK (Tq q) h out.1 (ride.carry q out.2) ∧ R q) hh) εS 0 0 :=
  ((rideStartSpec hst hcard R ride.δ ride.G (h + 3 + 5) ride.cubeG claim.point (by rw [hshape.1])
      (fun q ↦ claim.value + iotaSB h step claim + FPB (Tq q) h claim.weights claim.point [])).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨ha, hz, hR⟩ ↦
      ⟨claimTrueB_of_iota (Tq q) step h claim hshape.1 (CharTwo.add_eq_zero.1 ha), hz, hR⟩)
    (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun tm ↦
  if hτ : tm.1.length = 5 then
    have hlen : (claim.point ++ tm.1).length = h + 3 + 5 := by rw [List.length_append, hshape.1, hτ]
    have hZ := eqCubeSumF_eqFamily (claim.point ++ tm.1) (h + 3 + 5) 2 hlen ride.G ride.polyG
    ((packGNSpec (T := 0) hst hcard R
      (eqFamilyF_add
        (EqFamilyF.mono (FPB_eqFamily h claim.weights Tq claim.point hshape.1) (by norm_num : 2 ≤ 3))
        (EqFamilyF.mono (eqFamilyF_smul (fun _ ↦ tm.2) (eqFamilyF_prefix hZ)) (by norm_num : 2 ≤ 3)))
      (by norm_num) (g := gC3) (by norm_num) errG_c3 claim.point []
      (claim.value + iotaSB h step claim) rfl).mono
      (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hv, hR⟩ ↦ ⟨by
        linear_combination hv + CharTwo.add_self_eq_zero (FPB (Tq q) h claim.weights claim.point [] +
          tm.2 * eqCubeSumF (claim.point ++ tm.1) (h + 3 + 5) (ride.G q) []), hR⟩)
      (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun vp ↦
    if hvp : vp.2.length = h + 3 then
      have hZt : PlainFamilyF (fun q acc ↦ eqEvalF tm.1 acc *
          eqCubeSumF (claim.point ++ tm.1) (h + 3 + 5) (ride.G q) (vp.2 ++ acc)) 3 5 := by
        have ht := eqFamilyF_tail hZ vp.2
        rw [List.drop_left' (hshape.1.trans hvp.symm), hlen, hvp,
          show h + 3 + 5 - (h + 3) = 5 by omega] at ht
        exact ht
      ((sumcheckGSpec (T := 0) hst hcard R
        (plainFamilyF_add
          (plainFamilyF_mono
            (FXA_plain (fun q ↦ aTabA fun j ↦ ShatB (Tq q) h j vp.2)
              (fun q ↦ aTabB claim.weights fun j ↦ ShatB (Tq q) h j vp.2))
            (by norm_num : 2 ≤ 3) (by norm_num : 5 ≤ 9))
          (plainFamilyF_smul (fun _ ↦ tm.2) hZt)) (count := 4)
        (by norm_num) (by norm_num) (g := gC3) (by norm_num) errG_c3 5 [] vp.1 (by simp)).mono
        (fun _ (hd : vp.2.length = claim.point.length ∧ Doomed C _ _) ↦ Doomed.mono hd.2
          fun q ⟨hv, hR⟩ ↦ ⟨by
            rw [hv, FXA_nil_gtB, eqEvalF_nil_right, one_mul, List.append_nil, List.nil_append,
              FPB_full _ _ _ _ _ hshape.1 hvp], hR⟩)
        (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun l5 ↦
      if hl5 : l5.1.length = 5 then
        have hrxl : (vp.2 ++ l5.1).length = h + 3 + 5 := by rw [List.length_append, hvp, hl5]
        ((rideTurnSpec hst hcard R ride tm.1 tm.2 l5.1 l5.2 (vp.2 ++ l5.1) hrxl
            (fun q ↦ FXA (aTabA fun j ↦ ShatB (Tq q) h j vp.2)
              (aTabB claim.weights fun j ↦ ShatB (Tq q) h j vp.2) l5.1)).mono
          (fun _ (hd : l5.1.length = 5 ∧ Doomed C _ _) ↦ Doomed.mono hd.2 fun q ⟨hv, hR⟩ ↦ ⟨by
            rw [hv, List.nil_append, eqCubeSumF_full _ _ _ hrxl hlen], hR⟩)
          (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun t ↦
        ((sumcheckGSpec (T := 0) hst hcard R
          (plainFamilyF_add
            (plainFamilyF_mono
              (plainFamilyF_shift l5.1
                (FXA_plain (fun q ↦ aTabA fun j ↦ ShatB (Tq q) h j vp.2)
                  (fun q ↦ aTabB claim.weights fun j ↦ ShatB (Tq q) h j vp.2)))
              le_rfl (by rw [hl5] : 4 ≤ 9 - l5.1.length))
            (plainFamilyF_smul (fun _ ↦ t.2.1)
              (plainFamilyF_mono
                (tCubeSumF_plainFamily rideY 2 (fun q ↦ ride.W q t.1 (vp.2 ++ l5.1))
                  (fun q ↦ ride.polyW q t.1 (vp.2 ++ l5.1)))
                le_rfl (by norm_num : 4 ≤ rideY)))) (count := 3)
          (by norm_num) (by norm_num) (g := gC2) (by norm_num) errG_c2 4 [] t.2.2 (by simp)).mono
          (fun _ hd ↦ Doomed.mono hd fun q ⟨hv, hR⟩ ↦ ⟨by rw [hv, List.append_nil], hR⟩)
          (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun l4 ↦
        if hl4 : l4.1.length = 4 then
          ((tailSpecAK hst hcard R Tq h claim.weights (l5.1 ++ l4.1) vp.2 hvp l4.2
              (fun q ↦ ride.carry q ⟨vp.2 ++ l5.1, t.1, t.2.1, l4.1⟩)).mono
            (fun _ (hd : l4.1.length = 4 ∧ Doomed C _ _) ↦ Doomed.mono hd.2 fun q ⟨hv, hR⟩ ↦ ⟨by
              rw [hv, List.nil_append,
                FXA_full _ _ (show (l5.1 ++ l4.1).length = 9 by rw [List.length_append, hl5, hl4])]
              rfl, hR⟩)
            (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun c ↦
          (Spec.ret (Post := fun (out : KClaim E2 × RideSt) hh ↦ ClaimShapeB h out.1 ∧
              out.2.rx.length = h + 3 + 5 ∧ out.2.ry.length = 4 ∧
              Doomed C (fun q ↦ ClaimTrueK (Tq q) h out.1 (ride.carry q out.2) ∧ R q) hh)
            (c, ⟨vp.2 ++ l5.1, t.1, t.2.1, l4.1⟩)).mono
            (fun _ hd ↦ ⟨hd.1, hrxl, hl4, hd.2.2⟩) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
        else Spec.dead.mono (fun _ hh ↦ hl4 hh.1) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
      else Spec.dead.mono (fun _ hh ↦ hl5 hh.1) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hh ↦ hvp (hh.1.trans hshape.1)) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hh ↦ hτ hh.1) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl

open Classical in
/-- **The three A-layers with the riders**: from a doomed claim on the segment outputs (`statesOfB _ 0`) and a
doomed "the riders' table is zero on the cube" to a doomed claim on the segment inputs (`statesOfB _ 3`), true up to
the wiring's carried value past its first 13 challenges. Any claim of the right shape. -/
noncomputable def layersSpecR (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Iq : β → ℕ → ℕ → KeccakState) (h : ℕ) (ride : TyRide β (h + 3 + 5)) (claim : KClaim E2)
    (hs : ClaimShapeB h claim) :
    Spec (layersR h claim)
      (Doomed C (fun q ↦ ClaimTrueB (statesOfB (Iq q) 0) h claim ∧ ZeroOnF (ride.δ q) [] (h + 3 + 5) ∧ R q))
      (fun out hh ↦ ClaimShapeB h out.1 ∧ out.2.rx.length = h + 3 + 5 ∧ out.2.ry.length = 13 ∧
        Doomed C (fun q ↦ ClaimTrueK (statesOfB (Iq q) 3) h out.1 (ride.carry q out.2) ∧ R q) hh) εS 0 0 :=
  ((layerSpecAZ hst hcard R (fun q ↦ statesOfB (Iq q) 1) 0 h claim hs ride.δ (h + 3 + 5) (by omega)).mono
    (fun _ h' ↦ Doomed.mono h' fun q ⟨hc, hz, hR⟩ ↦
      ⟨(claimTrueB_round (Iq q) (by omega) h claim).2 hc, hz, hR⟩)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun c1 ↦
  if hc1 : ClaimShapeB h c1 then
    ((layerSpecR hst hcard R (fun q ↦ statesOfB (Iq q) 2) 1 h ride c1 hc1).mono
      (fun _ h' ↦ Doomed.mono h'.2 fun q ⟨hc, hz, hR⟩ ↦
        ⟨(claimTrueB_round (Iq q) (by omega) h c1).2 hc, hz, hR⟩)
      (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun cr ↦
    if hcr : ClaimShapeB h cr.1 ∧ cr.2.rx.length = h + 3 + 5 ∧ cr.2.ry.length = 4 then
      have hWp := tCubeSumF_plainFamily rideY 2 (fun q ↦ ride.W q cr.2.γ cr.2.rx)
        (fun q ↦ ride.polyW q cr.2.γ cr.2.rx)
      ((layerSpecAK hst hcard R (fun q ↦ statesOfB (Iq q) 3) 2 h cr.1 hcr.1
          (fun q acc ↦ cr.2.ρ * tCubeSumF rideY (ride.W q cr.2.γ cr.2.rx) (cr.2.ry ++ acc.drop (h + 3)))
          (eqFamilyF_congr
            (eqFamilyF_const (fun q ↦ cr.2.ρ * tCubeSumF rideY (ride.W q cr.2.γ cr.2.rx) cr.2.ry) _ 3)
            (fun q acc hacc ↦ by
              rw [List.drop_eq_nil_of_le (hacc.trans hcr.1.1.le), List.append_nil]))
          (fun pt hpt ↦ by
            have hp := plainFamilyF_smul (fun _ : β ↦ cr.2.ρ)
              (plainFamilyF_mono (plainFamilyF_shift cr.2.ry hWp) le_rfl
                (by rw [hcr.2.2]; norm_num : 9 ≤ rideY - cr.2.ry.length))
            intro q acc hacc
            have := hp q acc hacc
            simpa only [List.drop_left' hpt, List.append_assoc] using this)
          (fun _ _ ↦ True) (fun _ _ hn ↦ absurd trivial hn)).mono
        (fun _ h' ↦ Doomed.mono h'.2.2.2 fun q ⟨hc, _, hR⟩ ↦
          ⟨by
            have := (claimTrueK_round (Iq q) (show 2 < 3 by omega) h cr.1 _).2 hc
            simpa [TyRide.carry] using this, hR⟩)
        (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun c3 ↦
      (Spec.ret (Post := fun (out : KClaim E2 × RideSt) hh ↦ ClaimShapeB h out.1 ∧
          out.2.rx.length = h + 3 + 5 ∧ out.2.ry.length = 13 ∧
          Doomed C (fun q ↦ ClaimTrueK (statesOfB (Iq q) 3) h out.1 (ride.carry q out.2) ∧ R q) hh)
        (c3.1, { cr.2 with ry := cr.2.ry ++ c3.2 })).mono
        (fun _ hd ↦ ⟨hd.1, hcr.2.1, by simp [hcr.2.2, hd.2.1],
          Doomed.mono hd.2.2 fun q ⟨hc, hR⟩ ↦ ⟨by
            simpa [TyRide.carry, List.drop_left' hd.1.1] using hc, trivial, hR⟩⟩)
        (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ h' ↦ hcr ⟨h'.1, h'.2.1, h'.2.2.1⟩) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ h' ↦ hc1 h'.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl

/-! ## The ledger rows of the A-layer -/

/-- **Pin of ledger rows 3 and 4** (position rounds, pivot `β`): both are `(2, gC2)` and admitted, so editing
either row breaks this theorem. The third conjunct is `errG_grpEpsE` (definitional, true of every row): it records
that a row `(2, gC2)` is charged in the unit `errG gC2 2` that `layerSpecAK` and `tailSpecAK` spend per escape. It is
not a link from the ledger to the specs: nothing in `Solution`'s chain uses this theorem, and the counts live in
`Params17B.groups`' docstring. Row 2 (instance rounds, `(3, gC3)`) is pinned by `groups_layer_rows`. -/
theorem groups_alayer :
    ∀ i ∈ [3, 4], Params17B.groups.getD i (0, 0) = (2, gC2) ∧ Params17B.admits 2 gC2 = true ∧
      ∀ L₀ : ℕ, (L₀ : ℝ≥0∞) * errG gC2 2 =
        grpEpsE L₀ (Params17B.groups.getD i (0, 0)).1 (Params17B.groups.getD i (0, 0)).2 := by
  intro i hi
  have hrow : Params17B.groups.getD i (0, 0) = (2, gC2) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  exact ⟨hrow, by decide, fun L₀ ↦ by rw [hrow]; exact errG_grpEpsE L₀ gC2 2⟩

/-- **The per-layer rows of the ledger**: rows 2–4 of `Params17B.groups` are the A-layer's three groups, the
instance rounds `(3, gC3)` (`errG gC3 3` per escape in `layerSpecAK` and `layerSpecR`), the position rounds and the pivot `(2, gC2)`. -/
theorem groups_layer_rows : (Params17B.groups.drop 2).take 3 = [(3, gC3), (2, gC2), (2, gC2)] := by decide

/-- Control on the ledger: rows 3 and 4 are no longer the base's `(3, 2)` (degree-3 position rounds) and `(4, 3)`
(degree-4 batch `β`), and row 2 (instance rounds, degree 3) is not an A-layer row `(2, gC2)`. -/
theorem groups_alayer_ctl : Params17B.groups.getD 3 (0, 0) ≠ (3, 2) ∧
    Params17B.groups.getD 4 (0, 0) ≠ (4, 3) ∧ Params17B.groups.getD 2 (0, 0) ≠ (2, gC2) := by decide

end Lvm6.KBB
