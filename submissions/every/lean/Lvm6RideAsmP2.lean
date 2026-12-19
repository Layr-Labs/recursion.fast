-- New for M-c3c (C7 stage 2, package 3, E-assembly): the schedule `P2` meets the per-round and per-layer checks of
-- `Lvm6RideAsm` (decided), with the dependency relation `DepP` (a sub-chain's start reads its predecessor's end).
import Lvm6RideAsm
import Lvm6KTreeSpec

/-!
# `P2` meets the host-round checks

* `DepP r' r`: `r' = r` or one of them is an ancestor of the other (`Rider.after`, transitively); an end may only
  change the families of the riders related to it (a sponge layer's end rewrites the claim the later layers and the
  input end read, and its own and its ancestors' families read that claim: hence reflexive and symmetric, M-c3d).
* Per layer `L`: `nhOf L` host rounds carrying riders (8 on layer 0, whose last three are vacuous; 11 otherwise), the
  held riders `hl0 P L` (those in flight at the previous close), the challenge counts `cnt0 P L` (carried over the
  layers).
* **`P2_layersOK`**: every layer of `P2` satisfies `RoundOK` at each of its rounds, re-joins all held riders, ends the
  layer with exactly the riders in flight live, and those are distinct.
* `errG_join`: the join group `(1, 1)` is within `εS`.
-/

set_option autoImplicit false

namespace Lvm6.K.RideP

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm.E2V Lvm6.KPack
open Lvm.ASM (εS)
open scoped ENNReal

/-- The sub-chains whose end values a sub-chain's start reads, directly or through its predecessors
(`Rider.after`, transitively): its family may read what their ends write. -/
def ancestors : Ride.Rider → List Ride.Rider
  | .wire => [.zc]
  | .spL1 => [.spL0]
  | .spL2 => [.spL1, .spL0]
  | .spEnd => [.spL2, .spL1, .spL0]
  | _ => []

/-- `r'` and `r` are related through `r`'s end: `r' = r`, or one is an ancestor of the other. Since M-c3d reflexive
and symmetric: a sponge layer's end rewrites the claim its own family and its ancestors' families read, so
`EndOKD`'s keep fact cannot cover those (they have ended or are ending, never live or held afterwards). -/
def DepP (r' r : Ride.Rider) : Prop := r' = r ∨ r ∈ ancestors r' ∨ r' ∈ ancestors r

instance : DecidableRel DepP := fun a b ↦ by unfold DepP; infer_instance

/-- Host rounds carrying riders on layer `L`. -/
def nhOf (L : ℕ) : ℕ := if L = 0 then 8 else 11

/-- The held riders entering layer `L`. -/
def hl0 (P : List Ride.Stretch) : ℕ → List Ride.Rider
  | 0 => []
  | L + 1 => (inflightAt P L).map (·.r)

/-- The challenge counts entering layer `L`. -/
def cnt0 (P : List Ride.Stretch) : ℕ → Ride.Rider → ℕ
  | 0 => fun _ ↦ 0
  | L + 1 => cntAt P L (cnt0 P L) (nhOf L)

/-- `RoundOK` as a decidable conjunction. -/
def RoundOKp (P : List Ride.Stretch) (L : ℕ) (hl₀ : List Ride.Rider) (c₀ : Ride.Rider → ℕ) (h : ℕ) : Prop :=
  ((joinR P L h).reverse ++ lvAt P L h).Nodup ∧
  (∀ r ∈ (joinR P L h).reverse ++ lvAt P L h, r ∈ rideR P L h) ∧
  (∀ r ∈ hlAt P L hl₀ (h + 1), r ∉ rideR P L h) ∧
  (lvAt P L (h + 1) ++ endR P L h).Perm ((joinR P L h).reverse ++ lvAt P L h) ∧
  (∀ s ∈ startsAt P L h,
    (s.k₀ = 0 ∧ cntAt P L c₀ h s.r = 0 ∧ s.r ∉ hlAt P L hl₀ h) ∨ (s.k₀ ≠ 0 ∧ s.r ∈ hlAt P L hl₀ h)) ∧
  (∀ r ∈ rideR P L h, cntAt P L c₀ h r < r.len) ∧
  (∀ s ∈ endingAt P L h, ∀ r ∈ lvAt P L (h + 1) ++ hlAt P L hl₀ (h + 1), ¬ DepP r s.r) ∧
  (endingAt P L h).Pairwise (fun s s' ↦ ¬ DepP s'.r s.r) ∧
  (∀ s ∈ endingAt P L h, cntAt P L c₀ (h + 1) s.r = s.r.len)

instance (P : List Ride.Stretch) (L : ℕ) (hl₀ : List Ride.Rider) (c₀ : Ride.Rider → ℕ) (h : ℕ) :
    Decidable (RoundOKp P L hl₀ c₀ h) := by
  unfold RoundOKp; infer_instance

theorem RoundOKp.ok {P : List Ride.Stretch} {L : ℕ} {hl₀ : List Ride.Rider} {c₀ : Ride.Rider → ℕ} {h : ℕ}
    (H : RoundOKp P L hl₀ c₀ h) : RoundOK P L hl₀ c₀ DepP h :=
  ⟨H.1, H.2.1, H.2.2.1, H.2.2.2.1, H.2.2.2.2.1, H.2.2.2.2.2.1, H.2.2.2.2.2.2.1, H.2.2.2.2.2.2.2.1,
    H.2.2.2.2.2.2.2.2⟩

/-- The checks of one layer. -/
def LayerOKp (P : List Ride.Stretch) (L : ℕ) : Prop :=
  (∀ h < nhOf L, RoundOKp P L (hl0 P L) (cnt0 P L) h) ∧ hlAt P L (hl0 P L) (nhOf L) = [] ∧
  (lvAt P L (nhOf L)).Perm ((inflightAt P L).map (·.r)) ∧ ((inflightAt P L).map (·.r)).Nodup

instance (P : List Ride.Stretch) (L : ℕ) : Decidable (LayerOKp P L) := by
  unfold LayerOKp; infer_instance

/-- **`P2` meets the checks on all 24 host layers.** -/
theorem P2_layersOK : ∀ L < 24, LayerOKp Ride.P2 L := by decide +kernel

/-- The join group `(1, 1)` at one candidate is within `εS`. -/
theorem errG_join : ((1 : ℕ) : ℝ≥0∞) * errG gJoin 1 + 0 ≤ εS := errG_c1

/-! ## The host layers `1 … 23` with riders -/

/-- The driver log entering layer `L`. -/
def lg0 (P : List Ride.Stretch) : ℕ → List LogE
  | 0 => []
  | L + 1 => logAt P L (lg0 P L) (nhOf L)

theorem nhOf_ne {L : ℕ} (h : L ≠ 0) : nhOf L = 11 := if_neg h

theorem hokOf {P : List Ride.Stretch} (hP : ∀ L < 24, LayerOKp P L) {L : ℕ} (hL : L < 24) :
    ∀ h < nhOf L, RoundOK P L (hl0 P L) (cnt0 P L) DepP h :=
  fun h hh ↦ ((hP L hL).1 h hh).ok

open LeanVM.Semantics LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (States Shape afterRoundS statesOfS)

variable {σ β : Type} {C : List Ev → Set β} {T : ℝ≥0∞}

open Classical in
/-- **The host layers `d … 23` with riders** (`layersSpec6` with `layerSpecR`), for a schedule meeting the checks:
from doom of "the claim holds of the states at depth `d`, the driver invariant at `lg0 P d`, the held claims of the
riders in flight at `d − 1`" to doom of the same at depth 24. -/
noncomputable def layersSpecR [Finite β] (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Iq : β → ℕ → ℕ → KeccakState) (Pp : ℕ) (hβ : errG gC2 2 + T ≤ εS)
    (D : Driver σ) (P : List Ride.Stretch) (hP : ∀ L < 24, LayerOKp P L)
    (Fr : Ride.Rider → σ → List E2 → β → E2) (hFr : ∀ r d, PlainFamilyF (fun q l ↦ Fr r d l q) 3 r.len)
    (DI : List LogE → σ → β → Prop) {SI : List LogE → σ → Prop} (hE : EndOKD D C Fr DI SI DepP εS 0)
    (hJ : JoinOKD D Fr DI SI) :
    (n d : ℕ) → d + n + 1 = 24 → d ≠ 0 → (claim : KClaim E2) → ClaimShapeF Pp claim → (st : St σ) →
      CntOK (cnt0 P d) st → SI (lg0 P d) st.d →
      Spec (layersR D P (Pp + 5) (List.range' d (n + 1)) claim st)
        (Doomed C (fun q ↦ ClaimTrueF (statesOfS Shape.tape Pp (Iq q) d) Pp claim ∧ DI (lg0 P d) st.d q ∧
          HeldOK Fr (hl0 P d) st q ∧ R q))
        (fun r h ↦ (ClaimShapeF Pp r.1 ∧ CntOK (cnt0 P 24) r.2 ∧ SI (lg0 P 24) r.2.d) ∧
          Doomed C (fun q ↦ ClaimTrueF (statesOfS Shape.tape Pp (Iq q) 24) Pp r.1 ∧ DI (lg0 P 24) r.2.d q ∧
            HeldOK Fr (hl0 P 24) r.2 q ∧ R q) h) εS 0 T
  | 0, d, hd, hd0, claim, hs, st, hc, hsi => by
    obtain rfl : d = 23 := by omega
    exact ((layerSpecR (T := T) hst hcard R (fun q ↦ statesOfS Shape.tape Pp (Iq q) (23 + 1)) Pp claim hs
        (by rw [Nat.cast_one, one_mul]; exact hβ) D P 23 hd0 (lg0 P 23) (hl0 P 23) (cnt0 P 23) DepP Fr hFr DI hE hJ
        (fun h hh ↦ hokOf hP (by norm_num) h (by rw [nhOf_ne hd0]; exact hh))
        (by rw [← nhOf_ne hd0]; exact (hP 23 (by norm_num)).2.1)
        (by rw [← nhOf_ne hd0]; exact (hP 23 (by norm_num)).2.2.1) (hP 23 (by norm_num)).2.2.2
        errG_join st hc hsi).mono
      (fun _ h' ↦ Doomed.mono h' fun q ⟨hc, hR⟩ ↦
        ⟨(claimTrue_roundSF Shape.tape_ok Pp (Iq q) (by decide) claim).2 hc, hR⟩)
      (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun r ↦
    (Spec.ret (Post := fun (r : KClaim E2 × St σ) h ↦ (ClaimShapeF Pp r.1 ∧ CntOK (cnt0 P 24) r.2 ∧
          SI (lg0 P 24) r.2.d) ∧
          Doomed C (fun q ↦ ClaimTrueF (statesOfS Shape.tape Pp (Iq q) 24) Pp r.1 ∧ DI (lg0 P 24) r.2.d q ∧
            HeldOK Fr (hl0 P 24) r.2 q ∧ R q) h) _).mono
      (fun _ h' ↦ h') (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  | n + 1, d, hd, hd0, claim, hs, st, hc, hsi =>
    ((layerSpecR (T := 0) hst hcard R (fun q ↦ statesOfS Shape.tape Pp (Iq q) (d + 1)) Pp claim hs errG_c2
        D P d hd0 (lg0 P d) (hl0 P d) (cnt0 P d) DepP Fr hFr DI hE hJ
        (fun h hh ↦ hokOf hP (by omega) h (by rw [nhOf_ne hd0]; exact hh))
        (by rw [← nhOf_ne hd0]; exact (hP d (by omega)).2.1)
        (by rw [← nhOf_ne hd0]; exact (hP d (by omega)).2.2.1) (hP d (by omega)).2.2.2
        errG_join st hc hsi).mono
      (fun _ h' ↦ Doomed.mono h' fun q ⟨hc, hR⟩ ↦
        ⟨(claimTrue_roundSF Shape.tape_ok Pp (Iq q) (show d < 24 by omega) claim).2 hc, hR⟩)
      (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun r ↦
    if hc' : ClaimShapeF Pp r.1 ∧ CntOK (cnt0 P (d + 1)) r.2 ∧ SI (lg0 P (d + 1)) r.2.d then
      (layersSpecR hst hcard R Iq Pp hβ D P hP Fr hFr DI hE hJ n (d + 1) (by omega) (by omega) r.1 hc'.1 r.2
          hc'.2.1 hc'.2.2).mono
        (fun _ h' ↦ h'.2.mono fun q ⟨hct, hdi, hh, hR⟩ ↦ ⟨hct, by rw [lg0, nhOf_ne hd0] at hdi; exact hdi, hh, hR⟩)
        (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ h' ↦ hc' ⟨h'.1.1, by rw [cnt0, nhOf_ne hd0]; exact h'.1.2.1,
        by rw [lg0, nhOf_ne hd0]; exact h'.1.2.2⟩) (fun _ _ h' ↦ h')
      le_rfl le_rfl le_rfl

open Classical in
/-- **The tree head with riders** (`headSpec` with the riders' preamble after the lanes and the 24 host layers with
riders), followed by any continuation `K`: from doom of "the output claims are true, the riders' good relation `G`,
`R`" — the preamble moves `G` into the driver invariant at the empty log (`hPre`, for any static `X`). -/
noncomputable def headSpecR [Finite β] (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R G : β → Prop)
    (I : β → ℕ → KeccakState) (Pp : ℕ) {inst output : List E2} (hi : inst.length = Pp + 5)
    (ho : output.length = 25) (D : Driver σ) (P : List Ride.Stretch) (hP : ∀ L < 24, LayerOKp P L)
    (Fr : Ride.Rider → σ → List E2 → β → E2) (hFr : ∀ r d, PlainFamilyF (fun q l ↦ Fr r d l q) 3 r.len)
    (DI : List LogE → σ → β → Prop) {SI : List LogE → σ → Prop} (hE : EndOKD D C Fr DI SI DepP εS 0)
    (hJ : JoinOKD D Fr DI SI)
    (hPre : ∀ X : β → Prop, Nonempty (Spec D.pre (Doomed C (fun q ↦ X q ∧ G q))
      (fun d h ↦ SI [] d ∧ Doomed C (fun q ↦ X q ∧ DI [] d q) h) εS 0 0))
    {γ : Type} (K : List E2 → KClaim E2 × St σ → VerifierProgram γ) {Q : γ → List Ev → Prop}
    (hK : ∀ lanes r, lanes.length = 5 → Spec (K lanes r)
      (fun h ↦ (ClaimShapeF Pp r.1 ∧ CntOK (cnt0 P 24) r.2 ∧ SI (lg0 P 24) r.2.d) ∧
        Doomed C (fun q ↦ ClaimTrueF (statesOfS Shape.tape Pp (fun _ x ↦ I q x) 24) Pp r.1 ∧
          DI (lg0 P 24) r.2.d q ∧ HeldOK Fr (hl0 P 24) r.2 q ∧ R q) h) Q εS 0 T) :
    Spec (gPoint gSeg 4 >>= fun lanes ↦ D.pre >>= fun d ↦
        layersR D P (Pp + 5) (List.range 24) (firstClaimT inst (lanes.take 2 ++ [0, 0, 0]) output)
          ⟨d, fun _ ↦ [], fun _ ↦ 0⟩ >>= K lanes)
      (Doomed C (fun q ↦ outClaimsTrue4 (Pp + 5) (I q) inst output ∧ G q ∧ R q)) Q εS 0 T :=
  ((gPointSpec (T := 0) hst hcard (g := gSeg) (by norm_num) 4
      (ZeroAliveTakeF (fun q ↦ startDelta4 (Pp + 5) (I q) inst output) (fun q ↦ G q ∧ R q) 2) (errG 0 1)
      (fun acc q hq ↦ zeroAliveTakeG_escape (g := 0) (by norm_num) (fun q ↦ startDelta4 (Pp + 5) (I q) inst output)
        (fun q ↦ G q ∧ R q) 2 acc q hq)
      εS_lt_one (grp_le (by unfold grpEps epsS; norm_num))).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨_, hz, hR⟩ ↦ ⟨claims_of_zeroOn4 (Pp + 5) (I q) inst output hz, hR⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun lanes ↦
  if hl : lanes.length = 5 then
    have ha : (lanes.take 2).length = 2 := by simp [hl]
    ((hPre (fun q ↦ ((lanes.take 2).length ≤ 2 ∧
        ZeroOnF (startDelta4 (Pp + 5) (I q) inst output) (lanes.take 2) 2) ∧ R q)).some.mono
      (fun _ hd ↦ hd.2.mono fun q ⟨⟨⟨h1, h2⟩, hR⟩, hG⟩ ↦ ⟨h1, h2, hG, hR⟩) (fun _ _ h ↦ h)
      le_rfl le_rfl le_rfl).bind' fun d ↦
    if hsi0 : SI [] d then
    Spec.congr (p := layerR D P (Pp + 5) 0 (firstClaimT inst (lanes.take 2 ++ [0, 0, 0]) output)
        ⟨d, fun _ ↦ [], fun _ ↦ 0⟩ >>= fun r ↦ layersR D P (Pp + 5) (List.range' 1 (22 + 1)) r.1 r.2 >>= K lanes)
      (by rw [show List.range 24 = 0 :: List.range' 1 (22 + 1) by decide]; simp only [layersR, bind_assoc]) <|
    ((layerSpecRK (T := 0) hst hcard R (fun q ↦ statesOfS Shape.tape Pp (fun _ x ↦ I q x) 1) Pp
        (firstClaimT inst (lanes.take 2 ++ [0, 0, 0]) output) (firstClaimT_shape hi)
        (fun j hj ↦ by rw [firstClaimT_weightsK]; exact firstWeightsF_lanePt2 ha.le j hj) errG_c2
        D P (lg0 P 0) (hl0 P 0) (cnt0 P 0) DepP Fr hFr DI hE hJ
        (fun h hh ↦ hokOf hP (by norm_num) h hh) (hP 0 (by norm_num)).2.1 (hP 0 (by norm_num)).2.2.1
        (hP 0 (by norm_num)).2.2.2 errG_join ⟨d, fun _ ↦ [], fun _ ↦ 0⟩ (fun _ ↦ rfl) hsi0).mono
      (fun _ hd ↦ hd.2.mono fun q ⟨hct, hdi, _, hR⟩ ↦
        ⟨⟨⟨ha.le, zeroOn_of_firstT4 Pp (I q) hi ha ho
          ((claimTrue_roundSF Shape.tape_ok Pp (fun _ x ↦ I q x) (show 0 < 24 by norm_num) _).2 hct)⟩, hR⟩, hdi⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun c0 ↦
    if hc0 : ClaimShapeF Pp c0.1 ∧ CntOK (cnt0 P 1) c0.2 ∧ SI (lg0 P 1) c0.2.d then
      ((layersSpecR (T := 0) hst hcard R (fun q _ x ↦ I q x) Pp errG_c2' D P hP Fr hFr DI hE hJ 22 1 rfl
          one_ne_zero c0.1 hc0.1 c0.2 hc0.2.1 hc0.2.2).mono
        (fun _ h' ↦ h'.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun r ↦
      (hK lanes r hl).mono (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ h' ↦ hc0 h'.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hd ↦ hsi0 hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hl hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

open RecursionFast in
open Classical in
/-- **The tree phase hosting riders** (`treeSpecW` with `headSpecR`): from doom of "the tree is good, the riders'
good relation `G`, `R`" to doom of "the tree's claims hold, the driver invariant at the final log, `R`". -/
noncomputable def treeSpecR [Finite β] (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1) (stk : β → Stack)
    (h : Digest) (R G : β → Prop) (hT : T ≤ εS) (Pp : ℕ) (h21 : Pp ≤ 21)
    (D : Driver σ) (P : List Ride.Stretch) (hP : ∀ L < 24, LayerOKp P L) (h24 : inflightAt P 23 = [])
    (Fr : Ride.Rider → σ → List E2 → β → E2) (hFr : ∀ r d, PlainFamilyF (fun q l ↦ Fr r d l q) 3 r.len)
    (DI : List LogE → σ → β → Prop) {SI : List LogE → σ → Prop} (hE : EndOKD D C Fr DI SI DepP εS 0)
    (hJ : JoinOKD D Fr DI SI)
    (hPre : ∀ X : β → Prop, Nonempty (Spec D.pre (Doomed C (fun q ↦ X q ∧ G q))
      (fun d h ↦ SI [] d ∧ Doomed C (fun q ↦ X q ∧ DI [] d q) h) εS 0 0)) :
    Spec (treeProgR D P (Pp + 5)) (Doomed C (fun q ↦ TreeOkG (Pp + 5) (stk q) h ∧ G q ∧ R q))
      (fun o hist ↦ (TreeShape (Pp + 5) o.1 ∧ SI (lg0 P 24) o.2) ∧
        Doomed C (fun q ↦ TreeClaims (Pp + 5) (stk q) h o.1 ∧ DI (lg0 P 24) o.2 q ∧ R q) hist) εS 0 T :=
  Spec.congr (by simp only [treeProgR, show Pp + 5 - 2 = Pp + 3 by omega]) <|
  ((kReadsSpec (T := 0) hst (fun q ↦ TreeOkG (Pp + 5) (stk q) h ∧ G q ∧ R q) zero_le 3).mono
    (fun _ h' ↦ h') (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun δ ↦
  if hδ : δ.length = 3 + 1 then
  ((gPointSpec (T := 0) hst hcard (g := gRho) (by norm_num) (Pp + 3)
      (AliveR (Pp + 5) stk h (fun q ↦ G q ∧ R q) δ) (errG 0 1)
      (fun acc q hq ↦ aliveR_escape (N := Pp + 4) stk h (fun q ↦ G q ∧ R q) δ acc q hq)
      εS_lt_one (grp_le (grp_rho (by omega)))).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ha ↦ treeOkG_of_aliveR (N := Pp + 4) ha)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun ρ ↦
  if hρ : ρ.length = Pp + 4 then
  ((e2ReadsSpec (T := 0) hst (fun q ↦ AliveR (Pp + 5) stk h (fun q ↦ G q ∧ R q) δ ρ q) zero_le 7).mono
    (fun _ hd ↦ hd.2) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun dd ↦
  if hdd : dd.length = 7 + 1 then
  ((doomE2SampleSpec (T := 0) hst hcard (g := gU) (fun q ↦ AliveR (Pp + 5) stk h (fun q ↦ G q ∧ R q) δ ρ q)
      (fun u q ↦ AliveU (Pp + 5) stk h (fun q ↦ G q ∧ R q) δ ρ dd u q) (errG gU 1)
      (fun q hq ↦ aliveU_escape (N := Pp + 4) (by norm_num) stk h (fun q ↦ G q ∧ R q) δ hρ dd q hq) errG_c1).mono
    (fun _ hd ↦ hd.2) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun u ↦
  ((e2ReadsSpec (T := 0) hst (fun q ↦ AliveU (Pp + 5) stk h (fun q ↦ G q ∧ R q) δ ρ dd u q) zero_le 20).mono
    (fun _ h' ↦ h') (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun o' ↦
  if ho' : o'.length = 20 + 1 then
  (headSpecR (T := T) hst hcard
      (fun q ↦ WireOk (Pp + 5) (stk q) δ ρ dd ∧ RootOk (Pp + 5) (stk q) h ∧ R q) G
      (fun q ↦ inTree (Pp + 5) (stk q)) Pp (inst := u :: ρ) (output := oLow u dd ++ o')
      (by simp [hρ]) (by simp [oLow, ho']) D P hP Fr hFr DI hE hJ hPre
      (fun lanes r ↦ treeEnd6 (Pp + 5) r.1 >>= fun en ↦
        pure ((⟨δ, ρ, dd, u, oLow u dd ++ o', ⟨lanes, r.1⟩, en⟩ : TreeOut), r.2.d))
      (Q := fun o hist ↦ (TreeShape (Pp + 5) o.1 ∧ SI (lg0 P 24) o.2) ∧
        Doomed C (fun q ↦ TreeClaims (Pp + 5) (stk q) h o.1 ∧ DI (lg0 P 24) o.2 q ∧ R q) hist)
      (fun lanes r hl ↦
        if hcs : ClaimShapeF Pp r.1 ∧ SI (lg0 P 24) r.2.d then
        ((treeEndSpec hst hcard (fun q ↦ (WireOk (Pp + 5) (stk q) δ ρ dd ∧ RootOk (Pp + 5) (stk q) h ∧ R q) ∧
            DI (lg0 P 24) r.2.d q) stk Pp r.1 hcs.1 hT).mono
          (fun _ hp ↦ hp.2.mono fun q ⟨hct, hR', hdi⟩ ↦
            ⟨hct, hdi, fun r' hr' ↦ absurd hr' (by rw [hl0, h24]; simp), hR'⟩)
          (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun en ↦
        (Spec.ret (Post := fun (o : TreeOut × σ) hist ↦ (TreeShape (Pp + 5) o.1 ∧ SI (lg0 P 24) o.2) ∧
            Doomed C (fun q ↦ TreeClaims (Pp + 5) (stk q) h o.1 ∧ DI (lg0 P 24) o.2 q ∧ R q) hist)
          ((⟨δ, ρ, dd, u, oLow u dd ++ o', ⟨lanes, r.1⟩, en⟩ : TreeOut), r.2.d)).mono
          (fun _ hd' ↦ ⟨⟨⟨hδ, by simp [hρ], hdd, by simp [oLow, ho'], hl, by simpa using hcs.1, hd'.1,
              hd'.2.1, hd'.2.2.1⟩, hcs.2⟩,
            Doomed.mono hd'.2.2.2 fun q ⟨⟨hcols, hsl⟩, hdi, hR⟩ ↦ by
              obtain ⟨hW, hroot⟩ := treeCols_inv (N := Pp + 4)
                (out := ⟨δ, ρ, dd, u, oLow u dd ++ o', ⟨lanes, r.1⟩, en⟩) hcols
              exact ⟨hsl, ⟨hW, hroot, hR⟩, hdi⟩⟩)
          (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
        else Spec.dead.mono (fun _ hp ↦ hcs ⟨hp.1.1, hp.1.2.2⟩) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl)).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hout, hG, hW, hroot, hR⟩ ↦
      ⟨hW, hroot, fun m hm ↦ by
        have := hout m hm
        rw [oLow_append_getD u dd o' hm] at this
        exact this, hG, hR⟩)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd' ↦ ho' hd'.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd' ↦ hdd hd'.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd' ↦ hρ (hd'.1.trans (by omega))) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd' ↦ hδ hd'.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl

/-- `P2` has no rider in flight at the last layer's close. -/
theorem P2_inflight23 : inflightAt Ride.P2 23 = [] := by decide

#print axioms P2_layersOK
#print axioms errG_join
#print axioms layersSpecR
#print axioms headSpecR
#print axioms treeSpecR

end Lvm6.K.RideP
