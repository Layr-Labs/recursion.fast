-- New for M-f1 (H(0) fold, package F1): the host rounds with riders at a per-round count, the pivot of an H(0)
-- layer with riders in flight, and one H(0) host layer with riders (`layerSpecRH`).
import Lvm6RideAsm
import Lvm6RideProgK
import Lvm6KHLayer

/-!
# Host layers of kind `H` with riders

* **`roundsSpecN`**: `roundsSpec` for `rideRoundsN` (round `h` reads `cnt h` coefficients, `2 ≤ cnt h ≤ 4`). The
  combined family stays a cubic plain family (a quadratic slot round is lifted by `plain_mono`), so every round's
  group is today's `L₀ · errG gC3 3 + T`; a round reading fewer coefficients only constrains the prover more.
* **`pivotSpecR`**: the pivot with riders in flight (`m₀ m₁`, the riders' claims, `β`): the crossing as at `closeR`
  (`cross_bsum`, subtraction rule), then `β`'s escape `Lvm6.KH.pivot_escape` with the sent claims in the side
  predicate; the held claims are true. `β` enters no rider's point.
* **`layerSpecRH`**: an `H` layer with riders (`layerSpecR`'s statement with `layerRH` and nine host rounds).
-/

set_option autoImplicit false

namespace Lvm6.K.RideP

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front (Doomed Stable)
open Lvm.E2V Lvm6.KPack
open scoped ENNReal NNReal

variable {σ β : Type}
variable {C : List Ev → Set β} {L₀ : ℕ} {εmax T : ℝ≥0∞}

/-! ## Paused riders (main's decision (a), 2026-12-18)

On an `H` layer a stretch in flight may end on a round before the layer's last host round: the rider is **paused**
from its last ridden round to the layer's end (it rides no later round of the layer, its claim is read at the
pivot). The prover leaves it out of the round messages; the verifier derives each round's missing coefficient from
the running claim, which still holds the rider's share, so the share is carried through a paused round times its
challenge. A paused rider is, on that round, a rider with the plain degree-1 family `K·X` (`plain_held`), which lies
within every host round's family (degree `≤ 3`): no round's degree and no group change. Its weight after the rounds
`acc` is `pfac` (the product of the challenges of its paused rounds so far); at the pivot it is `heldFac`
(`pfac_inflight`). -/

/-- **Rider `r` is paused at round `h` of layer `L`**: it has a stretch in flight on `L` that ended before `h`. -/
def pausedAt (P : List Ride.Stretch) (L : ℕ) (r : Ride.Rider) (h : ℕ) : Bool :=
  (inflightAt P L).any fun s => s.r == r && decide (s.h₀ + s.n ≤ h)

/-- **The weight of a live rider's share after the host challenges `acc`**: the product of the challenges of the
rounds it was paused through (`1` while it rides). -/
def pfac (P : List Ride.Stretch) (L : ℕ) (r : Ride.Rider) (acc : List E2) : E2 :=
  ((List.range acc.length).map fun h => if pausedAt P L r h then acc.getD h 0 else 1).prod

/-- The riders' families weighted by `pfac` (the live sum of the invariant). -/
def frW (P : List Ride.Stretch) (L : ℕ) (Fr : Ride.Rider → σ → List E2 → β → E2) (acc : List E2)
    (r : Ride.Rider) (d : σ) (l : List E2) (q : β) : E2 :=
  pfac P L r acc * Fr r d l q

theorem pausedAt_mono {P : List Ride.Stretch} {L : ℕ} {r : Ride.Rider} {h h' : ℕ} (hle : h ≤ h')
    (hp : pausedAt P L r h = true) : pausedAt P L r h' = true := by
  unfold pausedAt at hp ⊢
  obtain ⟨s, hs, e⟩ := List.any_eq_true.1 hp
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at e
  exact List.any_eq_true.2 ⟨s, hs, by
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; exact ⟨e.1, by omega⟩⟩

theorem pfac_snoc (P : List Ride.Stretch) (L : ℕ) (r : Ride.Rider) {acc : List E2} {h : ℕ}
    (hacc : acc.length = h) (x : E2) :
    pfac P L r (acc ++ [x]) = pfac P L r acc * (if pausedAt P L r h then x else 1) := by
  subst hacc
  unfold pfac
  rw [List.length_append, List.length_singleton, List.range_succ, List.map_append, List.prod_append,
    List.map_singleton, List.prod_singleton]
  congr 1
  · exact congrArg List.prod (List.map_congr_left fun i hi ↦ by
      simp only [List.getD_append _ _ _ _ (List.mem_range.1 hi)])
  · rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
    rfl

/-- A rider not paused at `h` has weight `1` after at most `h + 1` challenges. -/
theorem pfac_one {P : List Ride.Stretch} {L : ℕ} {r : Ride.Rider} {h : ℕ} (hp : pausedAt P L r h = false)
    {acc : List E2} (hlen : acc.length ≤ h + 1) : pfac P L r acc = 1 := by
  unfold pfac
  refine List.prod_eq_one fun y hy ↦ ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
  have hi' := List.mem_range.1 hi
  have hpi : pausedAt P L r i = false := by
    rcases hpb : pausedAt P L r i
    · rfl
    · have := pausedAt_mono (show i ≤ h by omega) hpb
      rw [hp] at this
      exact absurd this Bool.false_ne_true
  simp only [hpi, Bool.false_eq_true, ↓reduceIte]

/-- On a stretch in flight (riders in flight distinct), being paused is being past the stretch's last round. -/
theorem pausedAt_inflight {P : List Ride.Stretch} {L : ℕ} {s : Ride.Stretch} (hs : s ∈ inflightAt P L)
    (hnd : ((inflightAt P L).map (·.r)).Nodup) (h : ℕ) :
    pausedAt P L s.r h = decide (s.h₀ + s.n ≤ h) := by
  unfold pausedAt
  by_cases hle : s.h₀ + s.n ≤ h
  · rw [decide_eq_true hle]
    exact List.any_eq_true.2 ⟨s, hs, by simp [hle]⟩
  · rw [decide_eq_false hle, Bool.eq_false_iff]
    intro ha
    obtain ⟨s', hs', e⟩ := List.any_eq_true.1 ha
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at e
    have hss : s' = s := List.inj_on_of_nodup_map hnd hs' hs e.1
    exact hle (hss ▸ e.2)

theorem prod_ite_range (f : ℕ → E2) (a : ℕ) (p : ℕ → Bool) (hp : ∀ h, p h = decide (a ≤ h)) : ∀ n : ℕ,
    ((List.range n).map fun h => if p h then f h else 1).prod = ((List.range' a (n - a)).map f).prod
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.prod_append, prod_ite_range f a p hp n]
    by_cases han : a ≤ n
    · rw [show n + 1 - a = n - a + 1 by omega, List.range'_concat, List.map_append, List.prod_append,
        show a + 1 * (n - a) = n by omega]
      simp [hp, han]
    · rw [show n + 1 - a = n - a by omega]
      simp [hp, han]

/-- **At the pivot the weight is the program's `heldFac`.** -/
theorem pfac_inflight {P : List Ride.Stretch} {L : ℕ} {s : Ride.Stretch} (hs : s ∈ inflightAt P L)
    (hnd : ((inflightAt P L).map (·.r)).Nodup) {nh : ℕ} {xs : List E2} (hx : xs.length = nh) :
    pfac P L s.r xs = heldFac nh s xs := by
  unfold pfac heldFac
  rw [hx]
  exact prod_ite_range (fun h => xs.getD h 0) (s.h₀ + s.n) (pausedAt P L s.r) (pausedAt_inflight hs hnd) nh

/-- **A paused round's family**: `K·Π l`, plain of degree 1 on one round (`K = K·0 + K·1`). -/
theorem plain_held (K : β → E2) : PlainFamilyF (fun q (l : List E2) ↦ K q * l.prod) 1 1 := by
  intro q acc hacc
  obtain rfl : acc = [] := List.eq_nil_of_length_eq_zero (by omega)
  exact ⟨(PolyLEF.const_mul PolyLEF.id (K q)).congr fun x ↦ by simp, by simp⟩

/-- **The rider at a host round** with its weight: riding (its own family on its points) or paused (`plain_held`). -/
def rideAtP (P : List Ride.Stretch) (L h : ℕ) (Fr : Ride.Rider → σ → List E2 → β → E2)
    (acts : List (Ride.Rider × E2)) (st : St σ) (acc : List E2) (r : Ride.Rider) : RideS.RideAt E2 β :=
  if r ∈ rideR P L h then ⟨muOf acts r * pfac P L r acc, fun q l ↦ Fr r st.d l q, st.pts r, 3, r.len⟩
  else ⟨muOf acts r * pfac P L r acc, fun q l ↦ Fr r st.d (st.pts r) q * l.prod, [], 1, 1⟩

theorem bindPt_d (P : List Ride.Stretch) (L h : ℕ) (x : E2) (st : St σ) :
    (bindPt P L h x st).d = st.d := rfl

theorem Sm_frW_one {P : List Ride.Stretch} {L : ℕ} (Fr : Ride.Rider → σ → List E2 → β → E2)
    (lv : List Ride.Rider) {acc : List E2} (h1 : ∀ r ∈ lv, pfac P L r acc = 1) (acts : List (Ride.Rider × E2))
    (st : St σ) (q : β) : Sm (frW P L Fr acc) lv acts st q = Sm Fr lv acts st q :=
  congrArg List.sum (List.map_congr_left fun r hr ↦ by simp only [frW, h1 r hr, one_mul])

/-- The combined family before the round's challenge: the host's and the weighted live sum. -/
theorem comb_P0 (P : List Ride.Stretch) (L h : ℕ) (Fr : Ride.Rider → σ → List E2 → β → E2)
    (acts : List (Ride.Rider × E2)) (st : St σ) (Fh : β → List E2 → E2) (acc : List E2) (q : β) :
    ∀ lv : List Ride.Rider, RideS.comb (fun q a ↦ Fh q (acc ++ a)) (lv.map (rideAtP P L h Fr acts st acc)) q [] =
      Fh q acc + Sm (frW P L Fr acc) lv acts st q
  | [] => by simp [RideS.comb, Sm]
  | r :: lv => by
    simp only [List.map_cons, RideS.comb, comb_P0 P L h Fr acts st Fh acc q lv, Sm, List.sum_cons, frW,
      rideAtP]
    split_ifs <;> simp only [List.append_nil, List.prod_nil, mul_one] <;> ring

/-- The combined family at the round's challenge `x`: the host's and the weighted live sum after the round (a
paused rider's weight takes the factor `x`, its points stay). -/
theorem comb_Px (P : List Ride.Stretch) (L h : ℕ) (Fr : Ride.Rider → σ → List E2 → β → E2)
    (acts : List (Ride.Rider × E2)) (st : St σ) (Fh : β → List E2 → E2) {acc : List E2} (hacc : acc.length = h)
    (x : E2) (q : β) : ∀ lv : List Ride.Rider,
    (∀ r ∈ lv, (r ∈ rideR P L h ∨ pausedAt P L r h = true) ∧ (r ∈ rideR P L h → pausedAt P L r h = false)) →
    RideS.comb (fun q a ↦ Fh q (acc ++ a)) (lv.map (rideAtP P L h Fr acts st acc)) q [x] =
      Fh q (acc ++ [x]) + Sm (frW P L Fr (acc ++ [x])) lv acts (bindPt P L h x st) q
  | [], _ => by simp [RideS.comb, Sm]
  | r :: lv, hlv => by
    obtain ⟨⟨hl, hf⟩, hrest⟩ := List.forall_mem_cons.1 hlv
    simp only [List.map_cons, RideS.comb, comb_Px P L h Fr acts st Fh hacc x q lv hrest, Sm, List.sum_cons, frW,
      pfac_snoc P L _ hacc, bindPt_d]
    by_cases hr : r ∈ rideR P L h
    · simp only [rideAtP, if_pos hr, bindPt_pts_mem hr, hf hr, Bool.false_eq_true, ↓reduceIte, mul_one]
      ring
    · have hp : pausedAt P L r h = true := hl.resolve_left hr
      simp only [rideAtP, if_neg hr, bindPt_pts_nmem hr, hp, ↓reduceIte, List.nil_append, List.prod_singleton]
      ring

/-- **The per-round checks of an `H` layer** (`RoundOK` with paused riders): a live rider rides the round or is
paused (`pausedAt`: in flight, past its stretch's last round; it then stays paused to the layer's end and never
rides again, `fresh`); a rider that joins, rides or ends on the round is not paused. The other fields as
`RoundOK`. -/
structure RoundOKH (P : List Ride.Stretch) (L : ℕ) (hl₀ : List Ride.Rider) (c₀ : Ride.Rider → ℕ)
    (Dep : Ride.Rider → Ride.Rider → Prop) (h : ℕ) : Prop where
  nodup : ((joinR P L h).reverse ++ lvAt P L h).Nodup
  live : ∀ r ∈ (joinR P L h).reverse ++ lvAt P L h, r ∈ rideR P L h ∨ pausedAt P L r h = true
  heldOff : ∀ r ∈ hlAt P L hl₀ (h + 1), r ∉ rideR P L h
  perm : (lvAt P L (h + 1) ++ endR P L h).Perm ((joinR P L h).reverse ++ lvAt P L h)
  src : ∀ s ∈ startsAt P L h,
    (s.k₀ = 0 ∧ cntAt P L c₀ h s.r = 0 ∧ s.r ∉ hlAt P L hl₀ h) ∨ (s.k₀ ≠ 0 ∧ s.r ∈ hlAt P L hl₀ h)
  left : ∀ r ∈ rideR P L h, cntAt P L c₀ h r < r.len
  keep : ∀ s ∈ endingAt P L h, ∀ r ∈ lvAt P L (h + 1) ++ hlAt P L hl₀ (h + 1), ¬ Dep r s.r
  keepE : (endingAt P L h).Pairwise fun s s' ↦ ¬ Dep s'.r s.r
  full : ∀ s ∈ endingAt P L h, cntAt P L c₀ (h + 1) s.r = s.r.len
  fresh : ∀ r ∈ joinR P L h ++ rideR P L h ++ endR P L h, pausedAt P L r h = false

/-- **The invariant before host round `h`** of an `H` layer: `RInv` with the live sum weighted by `pfac`. -/
def RInvP (P : List Ride.Stretch) (L : ℕ) (lg₀ : List LogE) (hl₀ : List Ride.Rider)
    (Fh : β → List E2 → E2) (Fr : Ride.Rider → σ → List E2 → β → E2) (DI : List LogE → σ → β → Prop)
    (R : β → Prop) (h : ℕ) (acc : List E2) (c : E2) (acts : List (Ride.Rider × E2)) (st : St σ) (q : β) : Prop :=
  c = Fh q acc + Sm (frW P L Fr acc) (lvAt P L h) acts st q ∧ DI (logAt P L lg₀ h) st.d q ∧
    HeldOK Fr (hlAt P L hl₀ h) st q ∧ R q

/-- `cross_bsum` with the pivot's weights: the crossing at an `H` pivot with paused riders (`split_cross`, any
weights, also a weight `0`: no extra error). -/
theorem cross_bsumP {h : List Ev} (P : List Ride.Stretch) (L : ℕ) (acts : List (Ride.Rider × E2)) (nh : ℕ)
    (xs : List E2) (Fr : Ride.Rider → β → E2) (Fh : β → E2) (R : β → Prop) (c : E2) (bs : List E2)
    (hd : Doomed C (fun q ↦ c = Fh q +
      ((inflightAt P L).map fun s ↦ muOf acts s.r * heldFac nh s xs * Fr s.r q).sum ∧ R q) h) :
    Doomed C (fun q ↦ RideS.Claims ((inflightAt P L).map fun s ↦ (muOf acts s.r * heldFac nh s xs, Fr s.r)) bs q ∧
      c + bsumP P L acts nh xs bs = Fh q ∧ R q) h := by
  have hw : ∀ q, ((inflightAt P L).map fun s ↦ muOf acts s.r * heldFac nh s xs * Fr s.r q).sum =
      RideS.wsum ((inflightAt P L).map fun s ↦ (muOf acts s.r * heldFac nh s xs, Fr s.r)) q := fun q ↦ by
    simp only [RideS.wsum, List.map_map]; rfl
  have hb : bsumP P L acts nh xs bs =
      RideS.wsumB ((inflightAt P L).map fun s ↦ (muOf acts s.r * heldFac nh s xs, Fr s.r)) bs := by
    simp only [bsumP, RideS.wsumB, List.zipWith_map_left]
  rw [hb]
  exact RideS.split_cross R Fh _ c bs (hd.mono fun q ⟨hc, hR⟩ ↦ ⟨by rw [hc, hw], hR⟩)

/-- The sent claims are the riders' whatever the weights. -/
theorem claims_reweight {ι : Type} (l : List ι) (a b : ι → E2) (G : ι → β → E2) (bs : List E2) (q : β)
    (hc : RideS.Claims (l.map fun s ↦ (a s, G s)) bs q) : RideS.Claims (l.map fun s ↦ (b s, G s)) bs q := by
  simpa only [RideS.Claims, List.forall₂_map_left_iff] using hc

section RoundsN

variable [Finite β] (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀)
  (D : Driver σ) (P : List Ride.Stretch) (L : ℕ) (lg₀ : List LogE) (hl₀ : List Ride.Rider)
  (c₀ : Ride.Rider → ℕ) (Dep : Ride.Rider → Ride.Rider → Prop)
  (Fh : β → List E2 → E2) (nh : ℕ) (hFh : PlainFamilyF Fh 3 nh)
  (Fr : Ride.Rider → σ → List E2 → β → E2) (hFr : ∀ r d, PlainFamilyF (fun q l ↦ Fr r d l q) 3 r.len)
  (DI : List LogE → σ → β → Prop) (R : β → Prop) {SI : List LogE → σ → Prop}
  (hE : EndOKD D C Fr DI SI Dep εmax T) (hJ : JoinOKD D Fr DI SI)
  (hok : ∀ h < nh, RoundOKH P L hl₀ c₀ Dep h)
  (he1 : (L₀ : ℝ≥0∞) * errG gJoin 1 + T ≤ εmax) (he3 : (L₀ : ℝ≥0∞) * errG gC3 3 + T ≤ εmax)
  (cnt : ℕ → ℕ) (hcn : ∀ h < nh, 2 ≤ cnt h ∧ cnt h ≤ 4)

include hst hcard hFh hFr hE hJ hok he1 he3 hcn

open Classical in
/-- **One host round with its joins and ends** (step 2): from the invariant at `h` to the invariant at `h + 1`. -/
noncomputable def roundSpecN (h : ℕ) (hh : h < nh) (acc : List E2) (hacc : acc.length = h) (c : E2)
    (acts : List (Ride.Rider × E2)) (st : St σ) (hcnt : CntOK (cntAt P L c₀ h) st)
    (hsi : SI (logAt P L lg₀ h) st.d) {γ : Type}
    (K : E2 → E2 × St σ → List (Ride.Rider × E2) → VerifierProgram γ) {Q : γ → List Ev → Prop}
    (hK : ∀ x ec acts', Spec (K x ec acts')
      (fun hist ↦ (CntOK (cntAt P L c₀ (h + 1)) ec.2 ∧ SI (logAt P L lg₀ (h + 1)) ec.2.d) ∧
        Doomed C (RInvP P L lg₀ hl₀ Fh Fr DI R (h + 1) (acc ++ [x]) ec.1 acts' ec.2) hist) Q εmax T T) :
    Spec (joins D st (startsAt P L h) c acts >>= fun ja ↦
        roundPolyE2 (cnt h) ja.1 none >>= fun msg ↦ e2Sample gC3 >>= fun x ↦
        ends D ja.2 (endingAt P L h) (polyEvalF msg x) (bindPt P L h x st) >>= fun ec ↦ K x ec ja.2)
      (Doomed C (RInvP P L lg₀ hl₀ Fh Fr DI R h acc c acts st)) Q εmax T T := by
  have ok := hok h hh
  have hfr : ∀ r ∈ joinR P L h ++ rideR P L h ++ endR P L h, pausedAt P L r h = false := ok.fresh
  -- the joins (the live sum weighted by `pfac`)
  refine ((joinsSpecS hst hcard D st (frW P L Fr acc) (fun q ↦ Fh q acc)
      (fun q ↦ DI (jlog P L h ++ logAt P L lg₀ h) st.d q ∧ HeldOK Fr (hlAt P L hl₀ (h + 1)) st q ∧ R q) he1
      (startsAt P L h) (lvAt P L h) c acts ok.nodup).mono (fun _ hd ↦ hd.mono ?_) (fun _ _ h ↦ h)
      le_rfl le_rfl le_rfl).bind' fun ja ↦ ?_
  swap
  · -- the joiners' claims and the invariant after the joins give the invariant before them
    rintro q ⟨hc, hb, hDI, hH, hR⟩
    have hb : ∀ s ∈ startsAt P L h, bOf D st s = Fr s.r st.d (st.pts s.r) q := fun s hs ↦ by
      rw [hb s hs, frW, pfac_one (hfr s.r (List.mem_append_left _ (List.mem_append_left _
        (List.mem_map_of_mem hs)))) (by omega), one_mul]
    refine ⟨hc, ?_, ?_, hR⟩
    · refine joinOKD_fold hJ st.d q ((startsAt P L h).filter fun s ↦ s.k₀ == 0) _ (fun s hs ↦ ?_) hDI
      obtain ⟨hs, hk⟩ := List.mem_filter.1 hs
      have hk : s.k₀ = 0 := by simpa using hk
      rcases ok.src s hs with ⟨_, hc0, _⟩ | ⟨hk', _⟩
      · have hb := hb s hs
        rw [bOf, if_pos hk] at hb
        rw [hb, List.eq_nil_of_length_eq_zero ((hcnt s.r).trans hc0)]
      · exact absurd hk hk'
    · intro r hr
      by_cases hj : r ∈ joinR P L h
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hj
        rcases ok.src s hs with ⟨_, _, hn⟩ | ⟨hk, _⟩
        · exact absurd hr hn
        · have hb := hb s hs
          rwa [bOf, if_neg hk] at hb
      · exact hH r (List.mem_filter.2 ⟨hr, by simpa using hj⟩)
  -- the combined round
  set lv' := (joinR P L h).reverse ++ lvAt P L h with hlv'
  have hrs : ∀ x ∈ lv'.map (rideAtP P L h Fr ja.2 st acc), RideS.RideOK x 1 := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    by_cases hride : r ∈ rideR P L h
    · have hl := ok.left r hride
      simp only [rideAtP, if_pos hride]
      exact ⟨hFr r st.d, le_rfl, by show 1 ≤ r.len - (st.pts r).length; rw [hcnt r]; omega⟩
    · simp only [rideAtP, if_neg hride]
      exact ⟨plain_held (fun q ↦ Fr r st.d (st.pts r) q), by show 1 ≤ 3; norm_num,
        by show 1 ≤ 1 - ([] : List E2).length; simp⟩
  have hlive : ∀ r ∈ lv', (r ∈ rideR P L h ∨ pausedAt P L r h = true) ∧
      (r ∈ rideR P L h → pausedAt P L r h = false) := fun r hr ↦
    ⟨ok.live r hr, fun hride ↦ hfr r (List.mem_append_left _ (List.mem_append_right _ hride))⟩
  have hFh1 : PlainFamilyF (fun q a ↦ Fh q (acc ++ a)) 3 1 :=
    RideS.plain_le (RideS.plain_shift hFh acc) (by omega)
  refine Spec.congr (p := sumcheckE2 gC3 ja.1 (cnt h) (List.replicate 1 none) >>= fun r ↦
      ends D ja.2 (endingAt P L h) r.2 (bindPt P L h (r.1.headD 0) st) >>= fun ec ↦ K (r.1.headD 0) ec ja.2)
    (by simp only [sumcheckE2, List.replicate, bind_assoc, pure_bind, List.headD]) ?_
  refine ((sumcheckGSpec hst hcard
      (fun q ↦ DI (jlog P L h ++ logAt P L lg₀ h) st.d q ∧ HeldOK Fr (hlAt P L hl₀ (h + 1)) st q ∧ R q)
      (RideS.comb_plain hFh1 _ hrs) (count := cnt h) (hcn h hh).1 (by have := (hcn h hh).2; omega)
      (g := gC3) (by norm_num) he3 1 [] ja.1 (by simp)).mono
    (fun _ hd ↦ hd.mono fun q ⟨hc, hR⟩ ↦ ⟨hc.trans (comb_P0 P L h Fr ja.2 st Fh acc q lv'), hR⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun rr ↦ ?_
  by_cases hr1 : rr.1.length = 1
  swap
  · exact Spec.dead.mono (fun _ hp ↦ hr1 hp.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  set x := rr.1.headD 0
  set st' := bindPt P L h x st with hst'
  -- the ends
  refine ((endsSpecD D Fr DI Dep hE ja.2
      (fun q ↦ Fh q (acc ++ [x]) + Sm (frW P L Fr (acc ++ [x])) (lvAt P L (h + 1)) ja.2 st' q)
      (fun q ↦ HeldOK Fr (hlAt P L hl₀ (h + 1)) st' q ∧ R q) (lvAt P L (h + 1) ++ hlAt P L hl₀ (h + 1))
      (endingAt P L h) (jlog P L h ++ logAt P L lg₀ h) rr.2 st' ok.keep ok.keepE
      (fun s hs ↦ (cnt_bindPt hcnt s.r).trans (ok.full s hs))
      (joinSI_fold hJ st.d ((startsAt P L h).filter fun s ↦ s.k₀ == 0) _ hsi)).mono
    (fun _ hp ↦ hp.2.mono ?_) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun ec ↦ ?_
  swap
  · rintro q ⟨hc, hDI, hH, hR⟩
    have hH' : HeldOK Fr (hlAt P L hl₀ (h + 1)) st q := fun r hr ↦ by
      have := hH r hr
      rwa [show st'.pts r = st.pts r from bindPt_pts_nmem (ok.heldOff r hr)] at this
    refine ⟨?_, hDI, hH', hR⟩
    have e1 := eq_single_of_length hr1
    have hend : ∀ r ∈ (endingAt P L h).map (·.r), pfac P L r (acc ++ [x]) = 1 := fun r hr ↦
      pfac_one (hfr r (List.mem_append_right _ hr)) (by simp [hacc])
    have hR' : RideS.comb (fun q a ↦ Fh q (acc ++ a)) (lv'.map (rideAtP P L h Fr ja.2 st acc)) q ([] ++ rr.1) =
        Fh q (acc ++ [x]) + Sm (frW P L Fr (acc ++ [x])) lv' ja.2 st' q := by
      rw [e1, List.nil_append]
      exact comb_Px P L h Fr ja.2 st Fh hacc x q lv' hlive
    rw [hc]
    simp only [endSumD_eq_Sm]
    rw [← Sm_frW_one Fr ((endingAt P L h).map (·.r)) hend, add_assoc, ← Sm_append,
      Sm_perm (frW P L Fr (acc ++ [x])) (l₁ := lvAt P L (h + 1) ++ (endingAt P L h).map (·.r)) ok.perm]
    exact hR'.symm
  -- the next rounds
  by_cases hk : (ec.2.pts = st'.pts ∧ ec.2.held = st'.held ∧
      (∀ r ∈ lvAt P L (h + 1) ++ hlAt P L hl₀ (h + 1), Fr r ec.2.d = Fr r st'.d) ∧
      SI (logAt P L lg₀ (h + 1)) ec.2.d)
  swap
  · exact Spec.dead.mono (fun _ hp ↦ hk hp.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  refine (hK x ec ja.2).mono (fun _ hp ↦ ⟨⟨fun r ↦ by rw [hk.1]; exact cnt_bindPt hcnt r, hk.2.2.2⟩,
    hp.2.mono fun q ⟨hc, hDI, hH, hR⟩ ↦ ⟨?_, hDI, ?_, hR⟩⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  · rw [hc, Sm_congr (frW P L Fr (acc ++ [x])) (lvAt P L (h + 1)) ja.2 (st := st') (st' := ec.2) (fun r hr ↦ by
      funext q; simp only [frW]; rw [hk.2.2.1 r (List.mem_append_left _ hr), hk.1])]
  · intro r hr
    rw [show st'.held r = ec.2.held r by rw [hk.2.1], hH r hr, hk.2.2.1 r (List.mem_append_right _ hr), hk.1]

open Classical in
/-- **The host rounds `h … h+k−1` with riders** (step 2, by induction over the rounds). -/
noncomputable def roundsSpecN : ∀ (k h : ℕ) (acc : List E2) (c : E2) (acts : List (Ride.Rider × E2)) (st : St σ),
    acc.length = h → h + k ≤ nh → CntOK (cntAt P L c₀ h) st → SI (logAt P L lg₀ h) st.d →
    Spec (rideRoundsN D P L cnt (List.range' h k) c acts st)
      (Doomed C (RInvP P L lg₀ hl₀ Fh Fr DI R h acc c acts st))
      (fun res hist ↦ res.1.length = k ∧ (CntOK (cntAt P L c₀ (h + k)) res.2.2.2 ∧
        SI (logAt P L lg₀ (h + k)) res.2.2.2.d) ∧
        Doomed C (RInvP P L lg₀ hl₀ Fh Fr DI R (h + k) (acc ++ res.1) res.2.1 res.2.2.1 res.2.2.2) hist)
      εmax T T
  | 0, h, acc, c, acts, st, _, _, hcnt, hsi =>
    (Spec.ret (Post := fun (res : List E2 × E2 × List (Ride.Rider × E2) × St σ) hist ↦ res.1.length = 0 ∧
        (CntOK (cntAt P L c₀ (h + 0)) res.2.2.2 ∧ SI (logAt P L lg₀ (h + 0)) res.2.2.2.d) ∧
        Doomed C (RInvP P L lg₀ hl₀ Fh Fr DI R (h + 0) (acc ++ res.1) res.2.1 res.2.2.1 res.2.2.2) hist)
      ([], c, acts, st)).mono (fun _ hd ↦ ⟨rfl, ⟨hcnt, hsi⟩, by simpa using hd⟩) (fun _ _ h ↦ h) le_rfl le_rfl
      le_rfl
  | k + 1, h, acc, c, acts, st, hacc, hk, hcnt, hsi =>
    Spec.congr (by simp only [List.range'_succ, rideRoundsN]) <|
    roundSpecN (hst := hst) (hcard := hcard) (D := D) (P := P) (L := L) (lg₀ := lg₀) (hl₀ := hl₀) (c₀ := c₀)
      (Dep := Dep) (Fh := Fh) (nh := nh) (hFh := hFh) (Fr := Fr) (hFr := hFr) (DI := DI) (R := R) (hE := hE)
      (hJ := hJ) (hok := hok) (he1 := he1) (he3 := he3) (cnt := cnt) (hcn := hcn) (h := h) (hh := by omega) (acc := acc) (hacc := hacc)
      (c := c) (acts := acts) (st := st) (hcnt := hcnt) (hsi := hsi) (fun x ec acts' ↦ rideRoundsN D P L cnt (List.range' (h + 1) k) ec.1 acts' ec.2 >>= fun res ↦
        pure (x :: res.1, res.2)) fun x ec acts' ↦
      if hc : CntOK (cntAt P L c₀ (h + 1)) ec.2 ∧ SI (logAt P L lg₀ (h + 1)) ec.2.d then
        ((roundsSpecN k (h + 1) (acc ++ [x]) ec.1 acts' ec.2 (by simp [hacc]) (by omega) hc.1 hc.2).mono
          (fun _ hp ↦ hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun res ↦
        (Spec.ret (Post := fun (res : List E2 × E2 × List (Ride.Rider × E2) × St σ) hist ↦
            res.1.length = k + 1 ∧ (CntOK (cntAt P L c₀ (h + (k + 1))) res.2.2.2 ∧
              SI (logAt P L lg₀ (h + (k + 1))) res.2.2.2.d) ∧
            Doomed C (RInvP P L lg₀ hl₀ Fh Fr DI R (h + (k + 1)) (acc ++ res.1) res.2.1 res.2.2.1 res.2.2.2) hist)
          (x :: res.1, res.2)).mono
          (fun _ hp ↦ ⟨by simp [hp.1], by rw [show h + (k + 1) = h + 1 + k by omega]; exact hp.2.1, by
            rw [show h + (k + 1) = h + 1 + k by omega]
            simpa using hp.2.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
      else Spec.dead.mono (fun _ hp ↦ hc hp.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end RoundsN

open LeanVM.Protocol.KeccakGkr (States Shape afterRoundS statesOfS)
open Lvm.ASM (εS)
open LeanVM.Protocol.EndToEnd.Front

open Classical in
/-- **The pivot of an `H` layer with riders in flight**: from doom of "the slot rounds' end value is the host's
`FHF` plus `Σ μ·Fr` over the riders in flight" to doom of "the next claim is true and the held claims of the riders
in flight are true". The state's `d` and points are unchanged (`β` binds no rider). -/
noncomputable def pivotSpecR [Finite β] (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Tq : β → States) (Pp : ℕ) (claim : KClaim E2) (s : E2)
    (point : List E2) (hpoint : point.length = Pp + 1) (lv : List E2 × E2) (hlv : lv.1.length = 9)
    (hβ : ((1 : ℕ) : ℝ≥0∞) * errG gC2 2 + T ≤ εS) (P : List Ride.Stretch) (L : ℕ)
    (hnd : ((inflightAt P L).map (·.r)).Nodup)
    (acts : List (Ride.Rider × E2)) (st : St σ) (Fr : Ride.Rider → σ → List E2 → β → E2) :
    Spec (pivotR P L acts st claim s point lv)
      (Doomed C (fun q ↦ lv.2 = KH.FHF (Tq q) Pp s claim.weights point lv.1 +
        ((inflightAt P L).map fun sx ↦ muOf acts sx.r * heldFac 9 sx lv.1 * Fr sx.r st.d (st.pts sx.r) q).sum ∧ R q))
      (fun r h ↦ (ClaimShapeF Pp r.1 ∧ r.2.d = st.d ∧ r.2.pts = st.pts) ∧
        Doomed C (fun q ↦ ClaimTrueF (Tq q) Pp r.1 ∧ HeldOK Fr ((inflightAt P L).map (·.r)) r.2 q ∧ R q) h)
      εS 0 T :=
  have hrz : (lv.1.take 6).length = 6 := by simp [hlv]
  have hρ : (lv.1.drop 6).length = 3 := by simp [hlv]
  have hsplit : lv.1.take 6 ++ lv.1.drop 6 = lv.1 := List.take_append_drop 6 lv.1
  (e2ReadsSpec (T := 0) hst (fun q ↦ lv.2 = KH.FHF (Tq q) Pp s claim.weights point lv.1 +
      ((inflightAt P L).map fun sx ↦ muOf acts sx.r * heldFac 9 sx lv.1 * Fr sx.r st.d (st.pts sx.r) q).sum ∧ R q) zero_le 1).bind'
    fun m ↦
  ((e2ReadsSpecT (T := 0) hst (fun q ↦ lv.2 = KH.FHF (Tq q) Pp s claim.weights point lv.1 +
      ((inflightAt P L).map fun sx ↦ muOf acts sx.r * heldFac 9 sx lv.1 * Fr sx.r st.d (st.pts sx.r) q).sum ∧ R q) zero_le
      (inflightAt P L).length).mono (fun _ hp ↦ hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun bs ↦
  if hb : bs.length = (inflightAt P L).length then
  ((doomE2SampleSpec (εmax := εS) (T := T) hst hcard
    (fun q ↦ lv.2 + bsumP P L acts 9 lv.1 bs = KH.FHF (Tq q) Pp s claim.weights point (lv.1.take 6 ++ lv.1.drop 6) ∧
      (RideS.Claims ((inflightAt P L).map fun sx ↦ (muOf acts sx.r, fun q ↦ Fr sx.r st.d (st.pts sx.r) q)) bs q ∧
        R q))
    (fun b q ↦ KH.pivotValue (lv.1.drop 6) (lv.2 + bsumP P L acts 9 lv.1 bs) (m.getD 0 0) (m.getD 1 0) b =
        (m.getD 0 0 * KH.slotMle (lv.1.drop 6 ++ [0])
            (KH.tabB (Tq q) Pp s claim.weights point (lv.1.take 6)) +
          m.getD 1 0 * KH.slotMle (lv.1.drop 6 ++ [1])
            (KH.tabB (Tq q) Pp s claim.weights point (lv.1.take 6))) +
        b * (KH.slotMle (lv.1.drop 6 ++ [0]) (KH.tabA (Tq q) Pp s point (lv.1.take 6)) +
          b * (KH.slotMle (lv.1.drop 6 ++ [1]) (KH.tabA (Tq q) Pp s point (lv.1.take 6)) +
            eqAtF (lv.1.drop 6 ++ [1]) 15)) ∧
      (RideS.Claims ((inflightAt P L).map fun sx ↦ (muOf acts sx.r, fun q ↦ Fr sx.r st.d (st.pts sx.r) q)) bs q ∧
        R q)) (errG gC2 2)
    (fun q hq ↦ by
      by_cases hR : RideS.Claims ((inflightAt P L).map fun sx ↦
          (muOf acts sx.r, fun q ↦ Fr sx.r st.d (st.pts sx.r) q)) bs q ∧ R q
      · refine (avgE_mono fun b ↦ indE_mono fun hb ↦ ⟨hb.1, hb.2.1⟩).trans (KH.pivot_escape (by norm_num) ?_)
        intro hv
        exact hq ⟨hv.trans (KH.FHF_pivot (Tq q) Pp s claim.weights point hrz hρ).symm, hR⟩
      · exact (avgE_mono fun b ↦ indE_mono (q := False) fun h ↦ hR h.2.2).trans
          ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)) hβ).mono
    (fun _ hp ↦ (cross_bsumP P L acts 9 lv.1 (fun r q ↦ Fr r st.d (st.pts r) q)
      (fun q ↦ KH.FHF (Tq q) Pp s claim.weights point lv.1) R lv.2 bs hp.2).mono
      fun q ⟨hv, hcl, hR⟩ ↦ ⟨claims_reweight (inflightAt P L) (fun sx ↦ muOf acts sx.r)
        (fun sx ↦ muOf acts sx.r * heldFac 9 sx lv.1) (fun sx q ↦ Fr sx.r st.d (st.pts sx.r) q) bs q hcl,
        hv.trans (by rw [hsplit]), hR⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun b ↦
  (Spec.ret (Post := fun (r : KClaim E2 × St σ) h ↦ (ClaimShapeF Pp r.1 ∧ r.2.d = st.d ∧ r.2.pts = st.pts) ∧
      Doomed C (fun q ↦ ClaimTrueF (Tq q) Pp r.1 ∧ HeldOK Fr ((inflightAt P L).map (·.r)) r.2 q ∧ R q) h)
    (KH.pivotClaim claim.weights s point (lv.1.take 6) (lv.1.drop 6) (lv.2 + bsumP P L acts 9 lv.1 bs)
      (m.getD 0 0) (m.getD 1 0) b, { st with held := heldOf P L bs st.held })).mono
    (fun _ hd ↦ ⟨⟨⟨instWeightsF_length s, hpoint, linearTransposeF_length _⟩, rfl, rfl⟩,
      Doomed.mono hd fun q ⟨htrue, hheld, hR⟩ ↦
        ⟨htrue.trans (KH.pivot_sum (Tq q) Pp s claim.weights point (lv.1.take 6) (lv.1.drop 6) hρ _ _ b),
          claims_of_held (muOf acts) (fun r q ↦ Fr r st.d (st.pts r) q) st.held (inflightAt P L) bs hb hnd
            (fun r hr ↦ hheld r hr), hR⟩⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hb hp.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

open Classical in
/-- **An `H` host layer with riders** (`layerSpecR`'s statement for `layerRH`: nine host rounds on `FHF`, the
pivot): from doom of "the claim holds of the states after the round, the driver invariant at log `lg₀`, the held
claims of `hl₀`" to doom of "the next claim holds, the driver invariant at the layer's log, the held claims of the
riders in flight". -/
noncomputable def layerSpecRH [Finite β] (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Tq : β → States) (Pp : ℕ) (claim : KClaim E2) (hshape : ClaimShapeF Pp claim)
    (hβ : ((1 : ℕ) : ℝ≥0∞) * errG gC2 2 + T ≤ εS)
    (D : Driver σ) (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) (L : ℕ) (lg₀ : List LogE)
    (hl₀ : List Ride.Rider) (c₀ : Ride.Rider → ℕ) (Dep : Ride.Rider → Ride.Rider → Prop)
    (Fr : Ride.Rider → σ → List E2 → β → E2) (hFr : ∀ r d, PlainFamilyF (fun q l ↦ Fr r d l q) 3 r.len)
    (DI : List LogE → σ → β → Prop) {SI : List LogE → σ → Prop} (hE : EndOKD D C Fr DI SI Dep εS 0)
    (hJ : JoinOKD D Fr DI SI)
    (hok : ∀ h < 9, RoundOKH P L hl₀ c₀ Dep h)
    (hcn : ∀ h < 9, 2 ≤ cntR kd P L h ∧ cntR kd P L h ≤ 4)
    (hhl : hlAt P L hl₀ 9 = []) (hinf : (lvAt P L 9).Perm ((inflightAt P L).map (·.r)))
    (hnd : ((inflightAt P L).map (·.r)).Nodup)
    (he1 : ((1 : ℕ) : ℝ≥0∞) * errG gJoin 1 + 0 ≤ εS) (st : St σ) (hcnt : CntOK c₀ st) (hsi : SI lg₀ st.d) :
    Spec (layerRH D kd P (Pp + 5) L claim st)
      (Doomed C (fun q ↦ ClaimTrueF (afterRoundS Shape.tape (Tq q) L) Pp claim ∧ DI lg₀ st.d q ∧
        HeldOK Fr hl₀ st q ∧ R q))
      (fun r h ↦ (ClaimShapeF Pp r.1 ∧ CntOK (cntAt P L c₀ 9) r.2 ∧ SI (logAt P L lg₀ 9) r.2.d) ∧
        Doomed C (fun q ↦ ClaimTrueF (Tq q) Pp r.1 ∧ DI (logAt P L lg₀ 9) r.2.d q ∧
          HeldOK Fr ((inflightAt P L).map (·.r)) r.2 q ∧ R q) h) εS 0 T :=
  (e2ReadsSpec (T := 0) hst _ zero_le 46).bind' fun product ↦
  (Spec.require
    (Pre := fun h ↦ product.length = 46 + 1 ∧
      Doomed C (fun q ↦ ClaimTrueF (afterRoundS Shape.tape (Tq q) L) Pp claim ∧ DI lg₀ st.d q ∧
        HeldOK Fr hl₀ st q ∧ R q) h)
    (Post := fun _ h ↦ product.length = 47 ∧ Doomed C (fun q ↦ (∀ c < 47, product.getD c 0 =
      (GpolyF (Tq q) Pp claim.point claim.weights).coeff c) ∧ (DI lg₀ st.d q ∧ HeldOK Fr hl₀ st q ∧ R q)) h)
    fun _ hpre hc ↦ ⟨hpre.1, Doomed.mono hpre.2 fun q ⟨hG, hR⟩ ↦
      ⟨product_checkF Shape.tape_ok (Tq q) L Pp claim hshape product hG hc, hR⟩⟩).bind' fun _ ↦
  if hlen : product.length = 47 then
    ((doomE2SampleSpec (εmax := εS) (T := 0) hst hcard _
      (fun s q ↦ polyEvalF product s = (GpolyF (Tq q) Pp claim.point claim.weights).eval s ∧
        (DI lg₀ st.d q ∧ HeldOK Fr hl₀ st q ∧ R q))
      (errG gC46 46) (fun q hq ↦ by
        by_cases hR : DI lg₀ st.d q ∧ HeldOK Fr hl₀ st q ∧ R q
        · exact (avgE_mono fun s ↦ indE_mono fun hs ↦ ⟨hs.1, hs.2.1⟩).trans
            (s_escapeG (by norm_num) hlen (natDegree_GpolyF _ _ _ _) fun h ↦ hq ⟨h, hR⟩)
        · exact (avgE_mono fun s ↦ indE_mono (q := False) fun h ↦ hR h.2.2).trans
            ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)) errG_c46).mono
      (fun _ h ↦ h.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun s ↦
    ((packGNSpec (T := 0) hst hcard (fun q ↦ DI lg₀ st.d q ∧ HeldOK Fr hl₀ st q ∧ R q)
      (EqFamilyF.mono (FPF_eqFamily Pp s claim.weights Tq claim.point hshape.2.1) (by norm_num : 2 ≤ 3))
      (by norm_num) (g := gC3) (by norm_num) errG_c3 claim.point [] (polyEvalF product s) rfl).mono
      (fun _ hd ↦ Doomed.mono hd fun q ⟨hv, hR⟩ ↦ ⟨by
        rw [hv, FPF_nil], hR⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun res ↦
    if hres : res.2.length = Pp + 1 then
      Spec.congr (p := rideRoundsN D P L (cntR kd P L) (List.range' 0 9) res.1 [] st >>= fun rr ↦
          pivotR P L rr.2.2.1 rr.2.2.2 claim s res.2 (rr.1, rr.2.1))
        (by rw [List.range_eq_range']) <|
      ((roundsSpecN (hst := hst) (hcard := hcard) (D := D) (P := P) (L := L) (lg₀ := lg₀) (hl₀ := hl₀)
          (c₀ := c₀) (Dep := Dep) (Fh := fun q acc ↦ KH.FHF (Tq q) Pp s claim.weights res.2 acc) (nh := 9)
          (hFh := KH.FHF_plain Pp s claim.weights Tq res.2) (Fr := Fr) (hFr := hFr) (DI := DI) (R := R)
          (hE := hE) (hJ := hJ) (hok := hok) (he1 := he1) (he3 := errG_c3) (cnt := cntR kd P L) (hcn := hcn)
          9 0 [] res.1 [] st rfl (by norm_num) hcnt hsi).mono
        (fun _ (hd : res.2.length = claim.point.length ∧ Doomed C _ _) ↦ Doomed.mono hd.2
          fun q ⟨hv, hdi, hheld, hR⟩ ↦ ⟨by
            rw [hv]
            beta_reduce
            rw [show Sm (frW P L Fr []) (lvAt P L 0) [] st q = 0 from rfl, add_zero, KH.FHF_nil, FXF_nil, List.nil_append,
              FPF_full _ _ _ _ _ _ hshape.2.1 hres, one_mul], hdi, hheld, hR⟩)
        (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun rr ↦
      if hrr : rr.1.length = 9 ∧ CntOK (cntAt P L c₀ 9) rr.2.2.2 ∧ SI (logAt P L lg₀ 9) rr.2.2.2.d then
        ((pivotSpecR hst hcard (fun q ↦ DI (logAt P L lg₀ 9) rr.2.2.2.d q ∧ R q) Tq Pp claim s res.2 hres
            (rr.1, rr.2.1) hrr.1 hβ P L hnd rr.2.2.1 rr.2.2.2 Fr).mono
          (fun _ hp ↦ by
            obtain ⟨_, _, hd⟩ := hp
            rw [Nat.zero_add, List.nil_append] at hd
            exact hd.mono fun q ⟨hc, hdi, hR⟩ ↦ by
              have hc' : rr.2.1 = KH.FHF (Tq q) Pp s claim.weights res.2 rr.1 +
                  ((inflightAt P L).map fun sx ↦ muOf rr.2.2.1 sx.r * heldFac 9 sx rr.1 *
                    Fr sx.r rr.2.2.2.d (rr.2.2.2.pts sx.r) q).sum := hc
              refine ⟨hc'.trans ?_, hdi, fun r hr ↦ absurd hr (by rw [hhl]; simp), hR⟩
              beta_reduce
              rw [Sm_perm (frW P L Fr rr.1) hinf]
              congr 1
              simp only [Sm, List.map_map]
              refine congrArg List.sum (List.map_congr_left fun sx hsx ↦ ?_)
              simp only [Function.comp_apply, frW, pfac_inflight hsx hnd hrr.1]
              ring)
          (fun r _ hp ↦ ⟨⟨hp.1.1, fun r' ↦ by rw [hp.1.2.2]; exact hrr.2.1 r', by rw [hp.1.2.1]; exact hrr.2.2⟩,
            hp.2.mono fun q ⟨hct, hdi, hheld, hR⟩ ↦ ⟨hct, hheld, by rw [← hp.1.2.1]; exact hdi, hR⟩⟩)
          le_rfl le_rfl le_rfl)
      else Spec.dead.mono (fun _ hp ↦ hrr ⟨hp.1, hp.2.1.1, hp.2.1.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ h ↦ hres (h.1.trans hshape.2.1)) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ h ↦ hlen h.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

#print axioms roundsSpecN
#print axioms pivotSpecR
#print axioms layerSpecRH

end Lvm6.K.RideP
