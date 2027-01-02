-- New for M-f1 (H(0) fold, package F1): the host layers, the tree head and the tree phase with riders over host
-- layers of either kind (`layersSpecRK`, `headSpecRK`, `treeSpecRK`), for any placement meeting the decidable
-- per-layer checks `LayerOKpK`.
import Lvm6RideAsmP2
import Lvm6RideAsmK

/-!
# The tree phase with riders on layers of two kinds

* `nhOfK kd L`: host rounds carrying riders on layer `L` (`K`: `nhOf L`, i.e. 8 on layer 0, else 11; `H`: 9);
  `cnt0K`, `lg0K`: the challenge counts and the driver log entering layer `L` (`cnt0`, `lg0` at `kdK`:
  `cnt0K_kdK`, `lg0K_kdK`).
* `LayerOKpK kd P L`: `LayerOKp` at `nhOfK`, and on an `H` layer every round reads 2 to 4 coefficients.
* `layerSpecRKd`: one host layer `L ≠ 0` of either kind (`layerSpecR` or `layerSpecRH`).
* **`layersSpecRK`**, **`headSpecRK`** (layer 0 of kind `K`), **`treeSpecRK`**: `layersSpecR`, `headSpecR`,
  `treeSpecR` for `treeProgRK kd`.
-/

set_option autoImplicit false

namespace Lvm6.K.RideP

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm.E2V Lvm6.KPack
open Lvm.ASM (εS)
open scoped ENNReal

/-- Host rounds carrying riders on layer `L` of the kind `kd L`. -/
def nhOfK (kd : ℕ → Ride.LKind) (L : ℕ) : ℕ :=
  match kd L with
  | .K => nhOf L
  | .H => 9

theorem nhOfK_K {kd : ℕ → Ride.LKind} {L : ℕ} (hk : kd L = .K) : nhOfK kd L = nhOf L := by
  simp only [nhOfK, hk]

theorem nhOfK_H {kd : ℕ → Ride.LKind} {L : ℕ} (hk : kd L = .H) : nhOfK kd L = 9 := by
  simp only [nhOfK, hk]

/-- The challenge counts entering layer `L`. -/
def cnt0K (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) : ℕ → Ride.Rider → ℕ
  | 0 => fun _ ↦ 0
  | L + 1 => cntAt P L (cnt0K kd P L) (nhOfK kd L)

/-- The driver log entering layer `L`. -/
def lg0K (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) : ℕ → List LogE
  | 0 => []
  | L + 1 => logAt P L (lg0K kd P L) (nhOfK kd L)

theorem cnt0K_kdK (P : List Ride.Stretch) : ∀ L, cnt0K Ride.kdK P L = cnt0 P L
  | 0 => rfl
  | L + 1 => by simp only [cnt0K, cnt0, cnt0K_kdK P L]; rfl

theorem lg0K_kdK (P : List Ride.Stretch) : ∀ L, lg0K Ride.kdK P L = lg0 P L
  | 0 => rfl
  | L + 1 => by simp only [lg0K, lg0, lg0K_kdK P L]; rfl

/-- `RoundOKH` (the per-round checks of an `H` layer, with paused riders) as a decidable conjunction. -/
def RoundOKpH (P : List Ride.Stretch) (L : ℕ) (hl₀ : List Ride.Rider) (c₀ : Ride.Rider → ℕ) (h : ℕ) : Prop :=
  ((joinR P L h).reverse ++ lvAt P L h).Nodup ∧
  (∀ r ∈ (joinR P L h).reverse ++ lvAt P L h, r ∈ rideR P L h ∨ pausedAt P L r h = true) ∧
  (∀ r ∈ hlAt P L hl₀ (h + 1), r ∉ rideR P L h) ∧
  (lvAt P L (h + 1) ++ endR P L h).Perm ((joinR P L h).reverse ++ lvAt P L h) ∧
  (∀ s ∈ startsAt P L h,
    (s.k₀ = 0 ∧ cntAt P L c₀ h s.r = 0 ∧ s.r ∉ hlAt P L hl₀ h) ∨ (s.k₀ ≠ 0 ∧ s.r ∈ hlAt P L hl₀ h)) ∧
  (∀ r ∈ rideR P L h, cntAt P L c₀ h r < r.len) ∧
  (∀ s ∈ endingAt P L h, ∀ r ∈ lvAt P L (h + 1) ++ hlAt P L hl₀ (h + 1), ¬ DepP r s.r) ∧
  (endingAt P L h).Pairwise (fun s s' ↦ ¬ DepP s'.r s.r) ∧
  (∀ s ∈ endingAt P L h, cntAt P L c₀ (h + 1) s.r = s.r.len) ∧
  (∀ r ∈ joinR P L h ++ rideR P L h ++ endR P L h, pausedAt P L r h = false)

instance (P : List Ride.Stretch) (L : ℕ) (hl₀ : List Ride.Rider) (c₀ : Ride.Rider → ℕ) (h : ℕ) :
    Decidable (RoundOKpH P L hl₀ c₀ h) := by
  unfold RoundOKpH; infer_instance

theorem RoundOKpH.ok {P : List Ride.Stretch} {L : ℕ} {hl₀ : List Ride.Rider} {c₀ : Ride.Rider → ℕ} {h : ℕ}
    (H : RoundOKpH P L hl₀ c₀ h) : RoundOKH P L hl₀ c₀ DepP h :=
  ⟨H.1, H.2.1, H.2.2.1, H.2.2.2.1, H.2.2.2.2.1, H.2.2.2.2.2.1, H.2.2.2.2.2.2.1, H.2.2.2.2.2.2.2.1,
    H.2.2.2.2.2.2.2.2.1, H.2.2.2.2.2.2.2.2.2⟩

/-- **The per-round checks of a layer of the kind `kd L`**: today's `RoundOKp` on a `K` layer (no pause), `RoundOKpH`
on an `H` layer (pauses from a rider's last ridden round to the layer's end, for a stretch in flight). -/
def RoundOKpK (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) (L : ℕ) (hl₀ : List Ride.Rider) (c₀ : Ride.Rider → ℕ)
    (h : ℕ) : Prop :=
  (kd L = .K → RoundOKp P L hl₀ c₀ h) ∧ (kd L = .H → RoundOKpH P L hl₀ c₀ h)

instance (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) (L : ℕ) (hl₀ : List Ride.Rider) (c₀ : Ride.Rider → ℕ)
    (h : ℕ) : Decidable (RoundOKpK kd P L hl₀ c₀ h) := by
  unfold RoundOKpK; infer_instance

/-- The checks of one layer of the kind `kd L`. -/
def LayerOKpK (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) (L : ℕ) : Prop :=
  (∀ h < nhOfK kd L, RoundOKpK kd P L (hl0 P L) (cnt0K kd P L) h) ∧ hlAt P L (hl0 P L) (nhOfK kd L) = [] ∧
  (lvAt P L (nhOfK kd L)).Perm ((inflightAt P L).map (·.r)) ∧ ((inflightAt P L).map (·.r)).Nodup ∧
  (kd L = .H → ∀ h < 9, 2 ≤ cntR kd P L h ∧ cntR kd P L h ≤ 4)

instance (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) (L : ℕ) : Decidable (LayerOKpK kd P L) := by
  unfold LayerOKpK; infer_instance

theorem layerOKpK_kdK (P : List Ride.Stretch) (L : ℕ) : LayerOKpK Ride.kdK P L ↔ LayerOKp P L := by
  have e : ∀ h, RoundOKpK Ride.kdK P L (hl0 P L) (cnt0 P L) h ↔ RoundOKp P L (hl0 P L) (cnt0 P L) h :=
    fun h ↦ ⟨fun H ↦ H.1 rfl, fun H ↦ ⟨fun _ ↦ H, fun e ↦ by cases e⟩⟩
  simp only [LayerOKpK, LayerOKp, nhOfK_K (rfl : Ride.kdK L = .K), cnt0K_kdK, e]
  exact ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, fun e ↦ by cases e⟩⟩

theorem hokOfK {kd : ℕ → Ride.LKind} {P : List Ride.Stretch} (hP : ∀ L < 24, LayerOKpK kd P L) {L : ℕ}
    (hL : L < 24) (hk : kd L = .K) : ∀ h < nhOfK kd L, RoundOK P L (hl0 P L) (cnt0K kd P L) DepP h :=
  fun h hh ↦ (((hP L hL).1 h hh).1 hk).ok

open LeanVM.Semantics LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (States Shape afterRoundS statesOfS)

variable {σ β : Type} {C : List Ev → Set β} {T : ℝ≥0∞}

open Classical in
/-- **One host layer `L ≠ 0` of either kind with riders** (`layerSpecR` on a `K` layer, `layerSpecRH` on an `H`
layer), at the layer's number of host rounds `nhOfK kd L`. -/
noncomputable def layerSpecRKd [Finite β] (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Tq : β → States) (Pp : ℕ) (claim : KClaim E2) (hshape : ClaimShapeF Pp claim)
    (hβ : ((1 : ℕ) : ℝ≥0∞) * errG gC2 2 + T ≤ εS)
    (D : Driver σ) (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) (L : ℕ) (hL : L ≠ 0) (lg₀ : List LogE)
    (hl₀ : List Ride.Rider) (c₀ : Ride.Rider → ℕ)
    (Fr : Ride.Rider → σ → List E2 → β → E2) (hFr : ∀ r d, PlainFamilyF (fun q l ↦ Fr r d l q) 3 r.len)
    (DI : List LogE → σ → β → Prop) {SI : List LogE → σ → Prop} (hE : EndOKD D C Fr DI SI DepP εS 0)
    (hJ : JoinOKD D Fr DI SI)
    (hok : ∀ h < nhOfK kd L, RoundOKpK kd P L hl₀ c₀ h)
    (hcn : kd L = .H → ∀ h < 9, 2 ≤ cntR kd P L h ∧ cntR kd P L h ≤ 4)
    (hhl : hlAt P L hl₀ (nhOfK kd L) = []) (hinf : (lvAt P L (nhOfK kd L)).Perm ((inflightAt P L).map (·.r)))
    (hnd : ((inflightAt P L).map (·.r)).Nodup)
    (st : St σ) (hcnt : CntOK c₀ st) (hsi : SI lg₀ st.d) :
    Spec (layerRK kd D P (Pp + 5) L claim st)
      (Doomed C (fun q ↦ ClaimTrueF (afterRoundS Shape.tape (Tq q) L) Pp claim ∧ DI lg₀ st.d q ∧
        HeldOK Fr hl₀ st q ∧ R q))
      (fun r h ↦ (ClaimShapeF Pp r.1 ∧ CntOK (cntAt P L c₀ (nhOfK kd L)) r.2 ∧
          SI (logAt P L lg₀ (nhOfK kd L)) r.2.d) ∧
        Doomed C (fun q ↦ ClaimTrueF (Tq q) Pp r.1 ∧ DI (logAt P L lg₀ (nhOfK kd L)) r.2.d q ∧
          HeldOK Fr ((inflightAt P L).map (·.r)) r.2 q ∧ R q) h) εS 0 T :=
  match hk : kd L with
  | .K =>
    have e : nhOfK kd L = 11 := by rw [nhOfK_K hk, nhOf_ne hL]
    Spec.congr (p := layerR D P (Pp + 5) L claim st) (layerRK_K hk D P (Pp + 5) claim st).symm <|
    (layerSpecR hst hcard R Tq Pp claim hshape hβ D P L hL lg₀ hl₀ c₀ DepP Fr hFr DI hE hJ
      (fun h hh ↦ ((hok h (by rw [e]; exact hh)).1 hk).ok) (by rw [← e]; exact hhl) (by rw [← e]; exact hinf) hnd
      errG_join st hcnt hsi).mono (fun _ h ↦ h) (fun _ _ hp ↦ by rw [e]; exact hp) le_rfl le_rfl le_rfl
  | .H =>
    have e : nhOfK kd L = 9 := nhOfK_H hk
    Spec.congr (p := layerRH D kd P (Pp + 5) L claim st) (layerRK_H hk D P (Pp + 5) claim st).symm <|
    (layerSpecRH hst hcard R Tq Pp claim hshape hβ D kd P L lg₀ hl₀ c₀ DepP Fr hFr DI hE hJ
      (fun h hh ↦ ((hok h (by rw [e]; exact hh)).2 hk).ok) (hcn hk) (by rw [← e]; exact hhl) (by rw [← e]; exact hinf) hnd
      errG_join st hcnt hsi).mono (fun _ h ↦ h) (fun _ _ hp ↦ by rw [e]; exact hp) le_rfl le_rfl le_rfl

open Classical in
/-- **The host layers `d … 23` of either kind with riders** (`layersSpecR` for `layersRK kd`). -/
noncomputable def layersSpecRK [Finite β] (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Iq : β → ℕ → ℕ → KeccakState) (Pp : ℕ) (hβ : errG gC2 2 + T ≤ εS)
    (D : Driver σ) (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) (hP : ∀ L < 24, LayerOKpK kd P L)
    (Fr : Ride.Rider → σ → List E2 → β → E2) (hFr : ∀ r d, PlainFamilyF (fun q l ↦ Fr r d l q) 3 r.len)
    (DI : List LogE → σ → β → Prop) {SI : List LogE → σ → Prop} (hE : EndOKD D C Fr DI SI DepP εS 0)
    (hJ : JoinOKD D Fr DI SI) :
    (n d : ℕ) → d + n + 1 = 24 → d ≠ 0 → (claim : KClaim E2) → ClaimShapeF Pp claim → (st : St σ) →
      CntOK (cnt0K kd P d) st → SI (lg0K kd P d) st.d →
      Spec (layersRK kd D P (Pp + 5) (List.range' d (n + 1)) claim st)
        (Doomed C (fun q ↦ ClaimTrueF (statesOfS Shape.tape Pp (Iq q) d) Pp claim ∧ DI (lg0K kd P d) st.d q ∧
          HeldOK Fr (hl0 P d) st q ∧ R q))
        (fun r h ↦ (ClaimShapeF Pp r.1 ∧ CntOK (cnt0K kd P 24) r.2 ∧ SI (lg0K kd P 24) r.2.d) ∧
          Doomed C (fun q ↦ ClaimTrueF (statesOfS Shape.tape Pp (Iq q) 24) Pp r.1 ∧ DI (lg0K kd P 24) r.2.d q ∧
            HeldOK Fr (hl0 P 24) r.2 q ∧ R q) h) εS 0 T
  | 0, d, hd, hd0, claim, hs, st, hc, hsi => by
    obtain rfl : d = 23 := by omega
    exact ((layerSpecRKd (T := T) hst hcard R (fun q ↦ statesOfS Shape.tape Pp (Iq q) (23 + 1)) Pp claim hs
        (by rw [Nat.cast_one, one_mul]; exact hβ) D kd P 23 hd0 (lg0K kd P 23) (hl0 P 23) (cnt0K kd P 23) Fr hFr
        DI hE hJ (hP 23 (by norm_num)).1 (hP 23 (by norm_num)).2.2.2.2 (hP 23 (by norm_num)).2.1
        (hP 23 (by norm_num)).2.2.1 (hP 23 (by norm_num)).2.2.2.1 st hc hsi).mono
      (fun _ h' ↦ Doomed.mono h' fun q ⟨hc, hR⟩ ↦
        ⟨(claimTrue_roundSF Shape.tape_ok Pp (Iq q) (by decide) claim).2 hc, hR⟩)
      (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun r ↦
    (Spec.ret (Post := fun (r : KClaim E2 × St σ) h ↦ (ClaimShapeF Pp r.1 ∧ CntOK (cnt0K kd P 24) r.2 ∧
          SI (lg0K kd P 24) r.2.d) ∧
          Doomed C (fun q ↦ ClaimTrueF (statesOfS Shape.tape Pp (Iq q) 24) Pp r.1 ∧ DI (lg0K kd P 24) r.2.d q ∧
            HeldOK Fr (hl0 P 24) r.2 q ∧ R q) h) _).mono
      (fun _ h' ↦ h') (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  | n + 1, d, hd, hd0, claim, hs, st, hc, hsi =>
    ((layerSpecRKd (T := 0) hst hcard R (fun q ↦ statesOfS Shape.tape Pp (Iq q) (d + 1)) Pp claim hs errG_c2
        D kd P d hd0 (lg0K kd P d) (hl0 P d) (cnt0K kd P d) Fr hFr DI hE hJ
        (hP d (by omega)).1 (hP d (by omega)).2.2.2.2 (hP d (by omega)).2.1
        (hP d (by omega)).2.2.1 (hP d (by omega)).2.2.2.1 st hc hsi).mono
      (fun _ h' ↦ Doomed.mono h' fun q ⟨hc, hR⟩ ↦
        ⟨(claimTrue_roundSF Shape.tape_ok Pp (Iq q) (show d < 24 by omega) claim).2 hc, hR⟩)
      (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun r ↦
    if hc' : ClaimShapeF Pp r.1 ∧ CntOK (cnt0K kd P (d + 1)) r.2 ∧ SI (lg0K kd P (d + 1)) r.2.d then
      (layersSpecRK hst hcard R Iq Pp hβ D kd P hP Fr hFr DI hE hJ n (d + 1) (by omega) (by omega) r.1 hc'.1 r.2
          hc'.2.1 hc'.2.2).mono
        (fun _ h' ↦ h'.2.mono fun q ⟨hct, hdi, hh, hR⟩ ↦ ⟨hct, hdi, hh, hR⟩)
        (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ h' ↦ hc' ⟨h'.1.1, h'.1.2.1, h'.1.2.2⟩) (fun _ _ h' ↦ h')
      le_rfl le_rfl le_rfl

theorem cnt0K_one {kd : ℕ → Ride.LKind} (h0 : kd 0 = .K) (P : List Ride.Stretch) :
    cnt0K kd P 1 = cntAt P 0 (cnt0K kd P 0) 8 := by
  show cntAt P 0 (cnt0K kd P 0) (nhOfK kd 0) = _
  rw [nhOfK_K h0]; rfl

theorem lg0K_one {kd : ℕ → Ride.LKind} (h0 : kd 0 = .K) (P : List Ride.Stretch) :
    lg0K kd P 1 = logAt P 0 (lg0K kd P 0) 8 := by
  show logAt P 0 (lg0K kd P 0) (nhOfK kd 0) = _
  rw [nhOfK_K h0]; rfl

open Classical in
/-- **The tree head with riders on layers of either kind** (`headSpecR` for `layersRK kd`; layer 0 is of kind
`K`). -/
noncomputable def headSpecRK [Finite β] (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R G : β → Prop)
    (I : β → ℕ → KeccakState) (Pp : ℕ) {inst output : List E2} (hi : inst.length = Pp + 5)
    (ho : output.length = 25) (D : Driver σ) (kd : ℕ → Ride.LKind) (h0 : kd 0 = .K) (P : List Ride.Stretch)
    (hP : ∀ L < 24, LayerOKpK kd P L)
    (Fr : Ride.Rider → σ → List E2 → β → E2) (hFr : ∀ r d, PlainFamilyF (fun q l ↦ Fr r d l q) 3 r.len)
    (DI : List LogE → σ → β → Prop) {SI : List LogE → σ → Prop} (hE : EndOKD D C Fr DI SI DepP εS 0)
    (hJ : JoinOKD D Fr DI SI)
    (hPre : ∀ X : β → Prop, Nonempty (Spec D.pre (Doomed C (fun q ↦ X q ∧ G q))
      (fun d h ↦ SI [] d ∧ Doomed C (fun q ↦ X q ∧ DI [] d q) h) εS 0 0))
    {γ : Type} (K : List E2 → KClaim E2 × St σ → VerifierProgram γ) {Q : γ → List Ev → Prop}
    (hK : ∀ lanes r, lanes.length = 5 → Spec (K lanes r)
      (fun h ↦ (ClaimShapeF Pp r.1 ∧ CntOK (cnt0K kd P 24) r.2 ∧ SI (lg0K kd P 24) r.2.d) ∧
        Doomed C (fun q ↦ ClaimTrueF (statesOfS Shape.tape Pp (fun _ x ↦ I q x) 24) Pp r.1 ∧
          DI (lg0K kd P 24) r.2.d q ∧ HeldOK Fr (hl0 P 24) r.2 q ∧ R q) h) Q εS 0 T) :
    Spec (gPoint gSeg 4 >>= fun lanes ↦ D.pre >>= fun d ↦
        layersRK kd D P (Pp + 5) (List.range 24) (firstClaimT inst (lanes.take 2 ++ [0, 0, 0]) output)
          ⟨d, fun _ ↦ [], fun _ ↦ 0⟩ >>= K lanes)
      (Doomed C (fun q ↦ outClaimsTrue4 (Pp + 5) (I q) inst output ∧ G q ∧ R q)) Q εS 0 T :=
  have e0 : nhOfK kd 0 = 8 := by rw [nhOfK_K h0]; rfl
  have hP0 := hP 0 (by norm_num)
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
        ⟨d, fun _ ↦ [], fun _ ↦ 0⟩ >>= fun r ↦ layersRK kd D P (Pp + 5) (List.range' 1 (22 + 1)) r.1 r.2 >>= K lanes)
      (by rw [show List.range 24 = 0 :: List.range' 1 (22 + 1) by decide]
          simp only [layersRK, layerRK_K h0, bind_assoc]) <|
    ((layerSpecRK (T := 0) hst hcard R (fun q ↦ statesOfS Shape.tape Pp (fun _ x ↦ I q x) 1) Pp
        (firstClaimT inst (lanes.take 2 ++ [0, 0, 0]) output) (firstClaimT_shape hi)
        (fun j hj ↦ by rw [firstClaimT_weightsK]; exact firstWeightsF_lanePt2 ha.le j hj) errG_c2
        D P (lg0K kd P 0) (hl0 P 0) (cnt0K kd P 0) DepP Fr hFr DI hE hJ
        (fun h hh ↦ hokOfK hP (by norm_num) h0 h (by rw [e0]; exact hh)) (by rw [← e0]; exact hP0.2.1)
        (by rw [← e0]; exact hP0.2.2.1) hP0.2.2.2.1 errG_join ⟨d, fun _ ↦ [], fun _ ↦ 0⟩ (fun _ ↦ rfl) hsi0).mono
      (fun _ hd ↦ hd.2.mono fun q ⟨hct, hdi, _, hR⟩ ↦
        ⟨⟨⟨ha.le, zeroOn_of_firstT4 Pp (I q) hi ha ho
          ((claimTrue_roundSF Shape.tape_ok Pp (fun _ x ↦ I q x) (show 0 < 24 by norm_num) _).2 hct)⟩, hR⟩, hdi⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun c0 ↦
    if hc0 : ClaimShapeF Pp c0.1 ∧ CntOK (cnt0K kd P 1) c0.2 ∧ SI (lg0K kd P 1) c0.2.d then
      ((layersSpecRK (T := 0) hst hcard R (fun q _ x ↦ I q x) Pp errG_c2' D kd P hP Fr hFr DI hE hJ 22 1 rfl
          one_ne_zero c0.1 hc0.1 c0.2 hc0.2.1 hc0.2.2).mono
        (fun _ h' ↦ h'.2.mono fun q ⟨hct, hdi, hh, hR⟩ ↦ ⟨hct, by rw [lg0K_one h0] at hdi; exact hdi, hh, hR⟩)
        (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun r ↦
      (hK lanes r hl).mono (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ h' ↦ hc0 ⟨h'.1.1, by rw [cnt0K_one h0]; exact h'.1.2.1,
        by rw [lg0K_one h0]; exact h'.1.2.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hd ↦ hsi0 hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hl hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

open RecursionFast in
open Classical in
/-- **The tree phase hosting riders on layers of either kind** (`treeSpecR` for `treeProgRK kd`): from doom of "the tree is good, the riders'
good relation `G`, `R`" to doom of "the tree's claims hold, the driver invariant at the final log, `R`". -/
noncomputable def treeSpecRK [Finite β] (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1) (stk : β → Stack)
    (h : Digest) (R G : β → Prop) (hT : T ≤ εS) (Pp : ℕ) (h21 : Pp ≤ 21)
    (D : Driver σ) (kd : ℕ → Ride.LKind) (h0 : kd 0 = .K) (P : List Ride.Stretch)
    (hP : ∀ L < 24, LayerOKpK kd P L) (h24 : inflightAt P 23 = [])
    (Fr : Ride.Rider → σ → List E2 → β → E2) (hFr : ∀ r d, PlainFamilyF (fun q l ↦ Fr r d l q) 3 r.len)
    (DI : List LogE → σ → β → Prop) {SI : List LogE → σ → Prop} (hE : EndOKD D C Fr DI SI DepP εS 0)
    (hJ : JoinOKD D Fr DI SI)
    (hPre : ∀ X : β → Prop, Nonempty (Spec D.pre (Doomed C (fun q ↦ X q ∧ G q))
      (fun d h ↦ SI [] d ∧ Doomed C (fun q ↦ X q ∧ DI [] d q) h) εS 0 0)) :
    Spec (treeProgRK kd D P (Pp + 5)) (Doomed C (fun q ↦ TreeOkG (Pp + 5) (stk q) h ∧ G q ∧ R q))
      (fun o hist ↦ (TreeShape (Pp + 5) o.1 ∧ SI (lg0K kd P 24) o.2) ∧
        Doomed C (fun q ↦ TreeClaims (Pp + 5) (stk q) h o.1 ∧ DI (lg0K kd P 24) o.2 q ∧ R q) hist) εS 0 T :=
  Spec.congr (by simp only [treeProgRK, show Pp + 5 - 2 = Pp + 3 by omega]) <|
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
  (headSpecRK (T := T) hst hcard
      (fun q ↦ WireOk (Pp + 5) (stk q) δ ρ dd ∧ RootOk (Pp + 5) (stk q) h ∧ R q) G
      (fun q ↦ inTree (Pp + 5) (stk q)) Pp (inst := u :: ρ) (output := oLow u dd ++ o')
      (by simp [hρ]) (by simp [oLow, ho']) D kd h0 P hP Fr hFr DI hE hJ hPre
      (fun lanes r ↦ treeEnd6 (Pp + 5) r.1 >>= fun en ↦
        pure ((⟨δ, ρ, dd, u, oLow u dd ++ o', ⟨lanes, r.1⟩, en⟩ : TreeOut), r.2.d))
      (Q := fun o hist ↦ (TreeShape (Pp + 5) o.1 ∧ SI (lg0K kd P 24) o.2) ∧
        Doomed C (fun q ↦ TreeClaims (Pp + 5) (stk q) h o.1 ∧ DI (lg0K kd P 24) o.2 q ∧ R q) hist)
      (fun lanes r hl ↦
        if hcs : ClaimShapeF Pp r.1 ∧ SI (lg0K kd P 24) r.2.d then
        ((treeEndSpec hst hcard (fun q ↦ (WireOk (Pp + 5) (stk q) δ ρ dd ∧ RootOk (Pp + 5) (stk q) h ∧ R q) ∧
            DI (lg0K kd P 24) r.2.d q) stk Pp r.1 hcs.1 hT).mono
          (fun _ hp ↦ hp.2.mono fun q ⟨hct, hR', hdi⟩ ↦
            ⟨hct, hdi, fun r' hr' ↦ absurd hr' (by rw [hl0, h24]; simp), hR'⟩)
          (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun en ↦
        (Spec.ret (Post := fun (o : TreeOut × σ) hist ↦ (TreeShape (Pp + 5) o.1 ∧ SI (lg0K kd P 24) o.2) ∧
            Doomed C (fun q ↦ TreeClaims (Pp + 5) (stk q) h o.1 ∧ DI (lg0K kd P 24) o.2 q ∧ R q) hist)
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

#print axioms layersSpecRK
#print axioms headSpecRK
#print axioms treeSpecRK

end Lvm6.K.RideP
