-- New for M-c3c (C7 stage 2, package 3, item E-assembly, steps 1–2): the host rounds of a tree layer carrying riders,
-- as one doom transfer (joins, the combined cubic round, the ends), by induction over the rounds; the interface the
-- riders' driver must meet (`EndOKD`, `JoinOKD`), stated with families that may read the driver's state.
import Lvm6RideJoint
import Lvm6KLayer

/-!
# The host rounds with riders (E-assembly, step 2)

The invariant before host round `h` of layer `L` (host challenges `acc` so far, claim `c`, join scalars `acts`,
riders' state `st`):

  `c = Fh(acc) + Σ_{r live} μ_r · Fr r st.d (st.pts r)  ∧  DI (log h) st.d  ∧  held claims of `hlAt h` true  ∧  R`

* the **live** riders `lvAt P L h`, the **held** riders `hlAt` (crossed into the layer, not yet re-joined), the
  **log** of fresh joins and ends `logAt`, the **counts** of bound challenges `cntAt` are static (schedule only);
* the per-round checks `RoundOK` (decidable for a concrete schedule) say: joiners are fresh, every live rider rides
  the host round (no pause), held riders do not ride, the enders are live, a fresh joiner has no challenge yet and a
  re-joiner is held, every riding rider has a round left, an end does not disturb the family of a rider still in
  the sum (`Dep`);
* the driver's interface: `EndOKD` (each end program moves `c = W + μ·Fr` to `c' = W`, extends the log, keeps the
  families of riders not depending on it) and `JoinOKD` (a fresh join may drop the rider's start claim from `DI`).

**`roundsSpec`**: from doom of the invariant at round `h` to doom of it at round `h + k`, every group within `εmax`
(joins `L₀·errG 1 1 + T`, rounds `L₀·errG gC3 3 + T`, ends as `EndOKD`).
-/

set_option autoImplicit false

namespace Lvm6.K.RideP

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front (Doomed Stable)
open Lvm.E2V Lvm6.KPack
open scoped ENNReal NNReal

/-! ## Static schedule data of a host layer -/

/-- A log entry: `(true, r)` a fresh join of `r`, `(false, r)` the end of `r`. -/
abbrev LogE := Bool × Ride.Rider

def joinR (P : List Ride.Stretch) (L h : ℕ) : List Ride.Rider := (startsAt P L h).map (·.r)
def endR (P : List Ride.Stretch) (L h : ℕ) : List Ride.Rider := (endingAt P L h).map (·.r)
def rideR (P : List Ride.Stretch) (L h : ℕ) : List Ride.Rider := (Ride.ridersAt P L h).map (·.1)

/-- Live riders before round `h`'s joins. -/
def lvAt (P : List Ride.Stretch) (L : ℕ) : ℕ → List Ride.Rider
  | 0 => []
  | h + 1 => ((joinR P L h).reverse ++ lvAt P L h).filter fun r ↦ decide (r ∉ endR P L h)

/-- The fresh joins of round `h`, as log entries (latest first). -/
def jlog (P : List Ride.Stretch) (L h : ℕ) : List LogE :=
  (((startsAt P L h).filter fun s ↦ s.k₀ == 0).map fun s ↦ (true, s.r)).reverse

/-- The ends of round `h`, as log entries (latest first). -/
def elog (P : List Ride.Stretch) (L h : ℕ) : List LogE :=
  ((endingAt P L h).map fun s ↦ (false, s.r)).reverse

def logAt (P : List Ride.Stretch) (L : ℕ) (lg₀ : List LogE) : ℕ → List LogE
  | 0 => lg₀
  | h + 1 => elog P L h ++ (jlog P L h ++ logAt P L lg₀ h)

def hlAt (P : List Ride.Stretch) (L : ℕ) (hl₀ : List Ride.Rider) : ℕ → List Ride.Rider
  | 0 => hl₀
  | h + 1 => (hlAt P L hl₀ h).filter fun r ↦ decide (r ∉ joinR P L h)

def cntAt (P : List Ride.Stretch) (L : ℕ) (c₀ : Ride.Rider → ℕ) : ℕ → Ride.Rider → ℕ
  | 0 => c₀
  | h + 1 => fun r ↦ cntAt P L c₀ h r + if r ∈ rideR P L h then 1 else 0

/-- **The per-round checks of the schedule** (decidable for a concrete schedule). -/
structure RoundOK (P : List Ride.Stretch) (L : ℕ) (hl₀ : List Ride.Rider) (c₀ : Ride.Rider → ℕ)
    (Dep : Ride.Rider → Ride.Rider → Prop) (h : ℕ) : Prop where
  nodup : ((joinR P L h).reverse ++ lvAt P L h).Nodup
  ride : ∀ r ∈ (joinR P L h).reverse ++ lvAt P L h, r ∈ rideR P L h
  heldOff : ∀ r ∈ hlAt P L hl₀ (h + 1), r ∉ rideR P L h
  perm : (lvAt P L (h + 1) ++ endR P L h).Perm ((joinR P L h).reverse ++ lvAt P L h)
  src : ∀ s ∈ startsAt P L h,
    (s.k₀ = 0 ∧ cntAt P L c₀ h s.r = 0 ∧ s.r ∉ hlAt P L hl₀ h) ∨ (s.k₀ ≠ 0 ∧ s.r ∈ hlAt P L hl₀ h)
  left : ∀ r ∈ rideR P L h, cntAt P L c₀ h r < r.len
  keep : ∀ s ∈ endingAt P L h, ∀ r ∈ lvAt P L (h + 1) ++ hlAt P L hl₀ (h + 1), ¬ Dep r s.r
  keepE : (endingAt P L h).Pairwise fun s s' ↦ ¬ Dep s'.r s.r
  /-- An ending rider has bound all its rounds (M-c3d: the end programs need the point's length). -/
  full : ∀ s ∈ endingAt P L h, cntAt P L c₀ (h + 1) s.r = s.r.len

/-! ## Sums over the live riders -/

variable {σ β : Type}

/-- `Σ μ_r · Fr r st.d (st.pts r)` over the riders `lv`. -/
def Sm (Fr : Ride.Rider → σ → List E2 → β → E2) (lv : List Ride.Rider) (acts : List (Ride.Rider × E2))
    (st : St σ) (q : β) : E2 :=
  (lv.map fun r ↦ muOf acts r * Fr r st.d (st.pts r) q).sum

/-- The held claims of the riders `hl` are true. -/
def HeldOK (Fr : Ride.Rider → σ → List E2 → β → E2) (hl : List Ride.Rider) (st : St σ) (q : β) : Prop :=
  ∀ r ∈ hl, st.held r = Fr r st.d (st.pts r) q

/-- The number of challenges each rider has bound. -/
def CntOK (cnt : Ride.Rider → ℕ) (st : St σ) : Prop := ∀ r, (st.pts r).length = cnt r

theorem muOf_cons_self (r : Ride.Rider) (μ : E2) (acts : List (Ride.Rider × E2)) :
    muOf ((r, μ) :: acts) r = μ := by
  simp only [muOf, List.find?_cons, beq_self_eq_true]
  rfl

theorem muOf_cons_ne {r r' : Ride.Rider} (h : r' ≠ r) (μ : E2) (acts : List (Ride.Rider × E2)) :
    muOf ((r, μ) :: acts) r' = muOf acts r' := by
  have hb : (r == r') = false := beq_false_of_ne fun e ↦ h e.symm
  simp only [muOf, List.find?_cons, hb]

theorem Sm_cons_fresh (Fr : Ride.Rider → σ → List E2 → β → E2) {r : Ride.Rider} {lv : List Ride.Rider}
    (hr : r ∉ lv) (μ : E2) (acts : List (Ride.Rider × E2)) (st : St σ) (q : β) :
    Sm Fr (r :: lv) ((r, μ) :: acts) st q = μ * Fr r st.d (st.pts r) q + Sm Fr lv acts st q := by
  have e : lv.map (fun r' ↦ muOf ((r, μ) :: acts) r' * Fr r' st.d (st.pts r') q) =
      lv.map (fun r' ↦ muOf acts r' * Fr r' st.d (st.pts r') q) :=
    List.map_congr_left fun r' hr' ↦ by rw [muOf_cons_ne (fun e : r' = r ↦ hr (e ▸ hr'))]
  simp only [Sm, List.map_cons, List.sum_cons, muOf_cons_self, e]

theorem Sm_append (Fr : Ride.Rider → σ → List E2 → β → E2) (l₁ l₂ : List Ride.Rider) (acts) (st : St σ) (q : β) :
    Sm Fr (l₁ ++ l₂) acts st q = Sm Fr l₁ acts st q + Sm Fr l₂ acts st q := by
  simp only [Sm, List.map_append, List.sum_append]

theorem Sm_perm (Fr : Ride.Rider → σ → List E2 → β → E2) {l₁ l₂ : List Ride.Rider} (hp : l₁.Perm l₂) (acts)
    (st : St σ) (q : β) : Sm Fr l₁ acts st q = Sm Fr l₂ acts st q :=
  (hp.map _).sum_eq

theorem Sm_congr (Fr : Ride.Rider → σ → List E2 → β → E2) (lv : List Ride.Rider) (acts) {st st' : St σ}
    (h : ∀ r ∈ lv, Fr r st'.d (st'.pts r) = Fr r st.d (st.pts r)) (q : β) :
    Sm Fr lv acts st' q = Sm Fr lv acts st q := by
  exact congrArg List.sum (List.map_congr_left fun r hr ↦ by rw [h r hr])

theorem rev_map_cons {α γ : Type} (f : α → γ) (s : α) (ss : List α) (l : List γ) :
    ((s :: ss).map f).reverse ++ l = (ss.map f).reverse ++ (f s :: l) := by
  simp

theorem eq_single_of_length {l : List E2} (h : l.length = 1) : l = [l.headD 0] := by
  rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
  · simp at h
  · rfl
  · simp at h

theorem comb_eq {F : Type} [Field F] (Fh : β → List F → F) :
    ∀ (rs : List (RideS.RideAt F β)) (q : β) (a : List F),
      RideS.comb Fh rs q a = Fh q a + (rs.map fun x ↦ x.ρ * x.fam q (x.pre ++ a)).sum
  | [], q, a => by simp only [RideS.comb, List.map_nil, List.sum_nil, add_zero]
  | x :: xs, q, a => by
    simp only [RideS.comb, List.map_cons, List.sum_cons, comb_eq Fh xs q a]
    ring

/-! ## The driver's interface with families that read its state -/

variable {C : List Ev → Set β} {L₀ : ℕ} {εmax T : ℝ≥0∞}

/-- **What a driver's end program must do**: for the sub-chain `r` ending at its point `pt`, the host's value
`c = W + μ·Fr r d pt` becomes `W` after the end values are read, the driver invariant moves from log `lg` to
`(false, r) :: lg`, and every family not depending on `r` (`¬ Dep r' r`) is unchanged. Group by group within
`εmax`. -/
def EndOKD (D : Driver σ) (C : List Ev → Set β) (Fr : Ride.Rider → σ → List E2 → β → E2)
    (DI : List LogE → σ → β → Prop) (SI : List LogE → σ → Prop) (Dep : Ride.Rider → Ride.Rider → Prop)
    (εmax T : ℝ≥0∞) : Prop :=
  ∀ (r : Ride.Rider) (lg : List LogE) (pt : List E2) (d : σ) (W : β → E2) (μ c : E2) (R : β → Prop),
    pt.length = r.len → SI lg d → Nonempty (Spec (D.endP r pt d >>= fun ed ↦ pure (c + μ * ed.1, ed.2))
      (Doomed C (fun q ↦ c = W q + μ * Fr r d pt q ∧ DI lg d q ∧ R q))
      (fun res h ↦ ((∀ r', ¬ Dep r' r → Fr r' res.2 = Fr r' d) ∧ SI ((false, r) :: lg) res.2) ∧
        Doomed C (fun q ↦ res.1 = W q ∧ DI ((false, r) :: lg) res.2 q ∧ R q) h) εmax T T)

/-- **A fresh join may drop the rider's start claim from the driver invariant.** -/
def JoinOKD (D : Driver σ) (Fr : Ride.Rider → σ → List E2 → β → E2) (DI : List LogE → σ → β → Prop)
    (SI : List LogE → σ → Prop) : Prop :=
  (∀ (r : Ride.Rider) (lg : List LogE) (d : σ) (q : β), D.start r d = Fr r d [] q → DI ((true, r) :: lg) d q →
    DI lg d q) ∧ ∀ (r : Ride.Rider) (lg : List LogE) (d : σ), SI lg d → SI ((true, r) :: lg) d

/-- M-c3f: the forward state invariant across the fresh joins of a round. -/
theorem joinSI_fold {D : Driver σ} {Fr : Ride.Rider → σ → List E2 → β → E2} {DI : List LogE → σ → β → Prop}
    {SI : List LogE → σ → Prop} (hJ : JoinOKD D Fr DI SI) (d : σ) :
    ∀ (l : List Ride.Stretch) (lg : List LogE), SI lg d → SI ((l.map fun s ↦ (true, s.r)).reverse ++ lg) d
  | [], _, h => by simpa using h
  | s :: l, lg, h => by
    rw [rev_map_cons]
    exact joinSI_fold hJ d l ((true, s.r) :: lg) (hJ.2 s.r lg d h)

theorem joinOKD_fold {D : Driver σ} {Fr : Ride.Rider → σ → List E2 → β → E2} {DI : List LogE → σ → β → Prop}
    {SI : List LogE → σ → Prop} (hJ : JoinOKD D Fr DI SI) (d : σ) (q : β) :
    ∀ (l : List Ride.Stretch) (lg : List LogE), (∀ s ∈ l, D.start s.r d = Fr s.r d [] q) →
      DI ((l.map fun s ↦ (true, s.r)).reverse ++ lg) d q → DI lg d q
  | [], _, _, h => by simpa using h
  | s :: l, lg, hs, h => by
    rw [rev_map_cons] at h
    exact hJ.1 s.r lg d q (hs s (by simp))
      (joinOKD_fold hJ d q l ((true, s.r) :: lg) (fun s' hs' ↦ hs s' (by simp [hs'])) h)

/-! ## Joins and ends over the live sum -/

/-- **The joins before a host round** over the live sum: from doom of "`c = W + Σ_live`, each joining rider's claim
true" to doom of "`c' = W + Σ` over the joiners and the live". One `G 1` group per join. -/
noncomputable def joinsSpecS [Finite β] (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) (D : Driver σ)
    (st : St σ) (Fr : Ride.Rider → σ → List E2 → β → E2) (W : β → E2) (R : β → Prop)
    (he : (L₀ : ℝ≥0∞) * errG gJoin 1 + T ≤ εmax) :
    ∀ (ss : List Ride.Stretch) (lv : List Ride.Rider) (c : E2) (acts : List (Ride.Rider × E2)),
    ((ss.map (·.r)).reverse ++ lv).Nodup →
    Spec (joins D st ss c acts)
      (Doomed C (fun q ↦ c = W q + Sm Fr lv acts st q ∧
        (∀ s ∈ ss, bOf D st s = Fr s.r st.d (st.pts s.r) q) ∧ R q))
      (fun res h ↦ Doomed C (fun q ↦ res.1 = W q + Sm Fr ((ss.map (·.r)).reverse ++ lv) res.2 st q ∧ R q) h)
      εmax T T
  | [], lv, c, acts, _ =>
    (Spec.ret (Post := fun (res : E2 × List (Ride.Rider × E2)) h ↦
      Doomed C (fun q ↦ res.1 = W q + Sm Fr ((([] : List Ride.Stretch).map (·.r)).reverse ++ lv) res.2 st q ∧
        R q) h) (c, acts)).mono
      (fun _ hd ↦ hd.mono fun q ⟨hc, hR⟩ ↦ ⟨by simpa using hc, by simp, hR⟩) (fun _ _ h ↦ h)
      le_rfl le_rfl le_rfl
  | s :: ss, lv, c, acts, hnd => by
    rw [rev_map_cons] at hnd
    have hfresh : s.r ∉ lv := (List.nodup_cons.1 (List.Nodup.of_append_right hnd)).1
    refine ((RideS.joinSpec hst hcard (g := gJoin) (by norm_num) c (bOf D st s)
        (fun q ↦ W q + Sm Fr lv acts st q) (fun q ↦ Fr s.r st.d (st.pts s.r) q)
        (fun q ↦ (∀ s' ∈ ss, bOf D st s' = Fr s'.r st.d (st.pts s'.r) q) ∧ R q) he).mono
      (fun _ hd ↦ hd.mono fun q ⟨hc, hb, hss, hR⟩ ↦ ⟨hc, by
        intro s' hs'
        simp only [List.mem_cons] at hs'
        rcases hs' with rfl | hs'
        · exact hb
        · exact hss s' hs', hR⟩)
      (fun _ _ h ↦ h) le_rfl zero_le le_rfl).bind' fun μ ↦ ?_
    refine (joinsSpecS hst hcard D st Fr W R he ss (s.r :: lv) (c + μ * bOf D st s) ((s.r, μ) :: acts)
      hnd).mono (fun _ hd ↦ hd.mono fun q ⟨hc, hss, hR⟩ ↦ ⟨?_, hss, hR⟩) (fun _ _ h ↦ ?_) le_rfl le_rfl le_rfl
    · rw [hc, Sm_cons_fresh Fr hfresh]; beta_reduce; ring
    · rw [rev_map_cons]; exact h

/-- `Σ μ·Fr` over the sub-chains ending after a host round (families reading the state). -/
def endSumD (Fr : Ride.Rider → σ → List E2 → β → E2) (acts : List (Ride.Rider × E2)) (st : St σ)
    (ss : List Ride.Stretch) (q : β) : E2 :=
  (ss.map fun s ↦ muOf acts s.r * Fr s.r st.d (st.pts s.r) q).sum

theorem endSumD_eq_Sm (Fr : Ride.Rider → σ → List E2 → β → E2) (acts) (st : St σ) (ss : List Ride.Stretch)
    (q : β) : endSumD Fr acts st ss q = Sm Fr (ss.map (·.r)) acts st q := by
  simp only [endSumD, Sm, List.map_map, Function.comp_def]

open Classical in
/-- **The ends after a host round** (`EndOKD` per sub-chain): from `c = W + Σ μ·Fr` over the ending sub-chains to
`c' = W`; points and held claims unchanged; the families of `K` unchanged. -/
noncomputable def endsSpecD (D : Driver σ) (Fr : Ride.Rider → σ → List E2 → β → E2)
    (DI : List LogE → σ → β → Prop) {SI : List LogE → σ → Prop} (Dep : Ride.Rider → Ride.Rider → Prop)
    (hE : EndOKD D C Fr DI SI Dep εmax T)
    (acts : List (Ride.Rider × E2)) (W : β → E2) (R : β → Prop) (K : List Ride.Rider) :
    ∀ (ss : List Ride.Stretch) (lg : List LogE) (c : E2) (st : St σ),
    (∀ s ∈ ss, ∀ r ∈ K, ¬ Dep r s.r) → ss.Pairwise (fun s s' ↦ ¬ Dep s'.r s.r) →
    (∀ s ∈ ss, (st.pts s.r).length = s.r.len) → SI lg st.d →
    Spec (ends D acts ss c st)
      (Doomed C (fun q ↦ c = W q + endSumD Fr acts st ss q ∧ DI lg st.d q ∧ R q))
      (fun res h ↦ (res.2.pts = st.pts ∧ res.2.held = st.held ∧ (∀ r ∈ K, Fr r res.2.d = Fr r st.d) ∧
          SI ((ss.map fun s ↦ (false, s.r)).reverse ++ lg) res.2.d) ∧
        Doomed C (fun q ↦ res.1 = W q ∧ DI ((ss.map fun s ↦ (false, s.r)).reverse ++ lg) res.2.d q ∧ R q) h)
      εmax T T
  | [], lg, c, st, _, _, _, hsi =>
    (Spec.ret (Post := fun (res : E2 × St σ) h ↦
      (res.2.pts = st.pts ∧ res.2.held = st.held ∧ (∀ r ∈ K, Fr r res.2.d = Fr r st.d) ∧
          SI ((([] : List Ride.Stretch).map fun s ↦ (false, s.r)).reverse ++ lg) res.2.d) ∧
        Doomed C (fun q ↦ res.1 = W q ∧
          DI ((([] : List Ride.Stretch).map fun s ↦ (false, s.r)).reverse ++ lg) res.2.d q ∧ R q) h) (c, st)).mono
      (fun _ hd ↦ ⟨⟨rfl, rfl, fun _ _ ↦ rfl, by simpa using hsi⟩, hd.mono fun q ⟨hc, hd', hR⟩ ↦
        ⟨by rw [show endSumD Fr acts st [] q = 0 from rfl, add_zero]; exact hc, hd', hR⟩⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  | s :: ss, lg, c, st, hK, hP, hlen, hsi => by
    have hP' := List.pairwise_cons.1 hP
    show Spec (D.endP s.r (st.pts s.r) st.d >>= fun ed ↦
      ends D acts ss (c + muOf acts s.r * ed.1) { st with d := ed.2 }) _ _ _ _ _
    refine Spec.congr (p := (D.endP s.r (st.pts s.r) st.d >>= fun ed ↦ pure (c + muOf acts s.r * ed.1, ed.2)) >>=
        fun res ↦ ends D acts ss res.1 { st with d := res.2 }) (by simp only [bind_assoc, pure_bind]) <|
      ((hE s.r lg (st.pts s.r) st.d (fun q ↦ W q + endSumD Fr acts st ss q) (muOf acts s.r) c R
        (hlen s List.mem_cons_self) hsi).some.mono
        (fun _ hd ↦ hd.mono fun q ⟨hc, hd', hR⟩ ↦ ⟨by
          rw [hc]; simp only [endSumD, List.map_cons, List.sum_cons]; ring, hd', hR⟩)
        (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun res ↦ ?_
    by_cases hk : (∀ r', ¬ Dep r' s.r → Fr r' res.2 = Fr r' st.d) ∧ SI ((false, s.r) :: lg) res.2
    · refine (endsSpecD D Fr DI Dep hE acts W R K ss ((false, s.r) :: lg) res.1 { st with d := res.2 }
        (fun s' hs' r hr ↦ hK s' (List.mem_cons_of_mem _ hs') r hr) hP'.2
        (fun s' hs' ↦ hlen s' (List.mem_cons_of_mem _ hs')) hk.2).mono
        (fun _ hp ↦ hp.2.mono fun q ⟨hc, hd', hR⟩ ↦ ⟨?_, hd', hR⟩) (fun _ _ h ↦ ⟨⟨h.1.1, h.1.2.1,
          fun r hr ↦ (h.1.2.2.1 r hr).trans (hk.1 r (hK s List.mem_cons_self r hr)),
          by rw [rev_map_cons]; exact h.1.2.2.2⟩, ?_⟩) le_rfl le_rfl le_rfl
      · rw [hc]
        exact congrArg (W q + ·) (congrArg List.sum (List.map_congr_left fun s' hs' ↦ by
          show muOf acts s'.r * Fr s'.r res.2 (st.pts s'.r) q = muOf acts s'.r * Fr s'.r st.d (st.pts s'.r) q
          rw [hk.1 s'.r (hP'.1 s' hs')]))
      · rw [rev_map_cons]; exact h.2
    · exact Spec.dead.mono (fun _ hp ↦ hk hp.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-! ## The host rounds -/

/-- **The invariant before host round `h`.** -/
def RInv (P : List Ride.Stretch) (L : ℕ) (lg₀ : List LogE) (hl₀ : List Ride.Rider) (Fh : β → List E2 → E2)
    (Fr : Ride.Rider → σ → List E2 → β → E2) (DI : List LogE → σ → β → Prop) (R : β → Prop) (h : ℕ)
    (acc : List E2) (c : E2) (acts : List (Ride.Rider × E2)) (st : St σ) (q : β) : Prop :=
  c = Fh q acc + Sm Fr (lvAt P L h) acts st q ∧ DI (logAt P L lg₀ h) st.d q ∧
    HeldOK Fr (hlAt P L hl₀ h) st q ∧ R q

theorem bindPt_pts_mem {P : List Ride.Stretch} {L h : ℕ} {x : E2} {st : St σ} {r : Ride.Rider}
    (hr : r ∈ rideR P L h) : (bindPt P L h x st).pts r = st.pts r ++ [x] := by
  have : (Ride.ridersAt P L h).any (fun rk ↦ rk.1 == r) = true := by
    obtain ⟨rk, hrk, e⟩ := List.mem_map.1 hr
    exact List.any_eq_true.2 ⟨rk, hrk, by simp [e]⟩
  simp only [bindPt, this, ↓reduceIte]

theorem bindPt_pts_nmem {P : List Ride.Stretch} {L h : ℕ} {x : E2} {st : St σ} {r : Ride.Rider}
    (hr : r ∉ rideR P L h) : (bindPt P L h x st).pts r = st.pts r := by
  have : (Ride.ridersAt P L h).any (fun rk ↦ rk.1 == r) = false := by
    rw [Bool.eq_false_iff]
    intro ha
    obtain ⟨rk, hrk, e⟩ := List.any_eq_true.1 ha
    exact hr (List.mem_map.2 ⟨rk, hrk, by simpa using e⟩)
  simp only [bindPt, this, Bool.false_eq_true, ↓reduceIte]

theorem cnt_bindPt {P : List Ride.Stretch} {L h : ℕ} {c₀ : Ride.Rider → ℕ} {x : E2} {st : St σ}
    (hc : CntOK (cntAt P L c₀ h) st) : CntOK (cntAt P L c₀ (h + 1)) (bindPt P L h x st) := fun r ↦ by
  by_cases hr : r ∈ rideR P L h
  · rw [bindPt_pts_mem hr, List.length_append, hc r]; simp only [cntAt, hr, ↓reduceIte, List.length_singleton]
  · rw [bindPt_pts_nmem hr, hc r]; simp only [cntAt, hr, ↓reduceIte, add_zero]

/-- The rider at a host round, for the combined-round lemma. -/
def rideAtOf (Fr : Ride.Rider → σ → List E2 → β → E2) (acts : List (Ride.Rider × E2)) (st : St σ)
    (r : Ride.Rider) : RideS.RideAt E2 β :=
  ⟨muOf acts r, fun q l ↦ Fr r st.d l q, st.pts r, 3, r.len⟩

section Rounds

variable [Finite β] (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀)
  (D : Driver σ) (P : List Ride.Stretch) (L : ℕ) (lg₀ : List LogE) (hl₀ : List Ride.Rider)
  (c₀ : Ride.Rider → ℕ) (Dep : Ride.Rider → Ride.Rider → Prop)
  (Fh : β → List E2 → E2) (nh : ℕ) (hFh : PlainFamilyF Fh 3 nh)
  (Fr : Ride.Rider → σ → List E2 → β → E2) (hFr : ∀ r d, PlainFamilyF (fun q l ↦ Fr r d l q) 3 r.len)
  (DI : List LogE → σ → β → Prop) (R : β → Prop) {SI : List LogE → σ → Prop}
  (hE : EndOKD D C Fr DI SI Dep εmax T) (hJ : JoinOKD D Fr DI SI)
  (hok : ∀ h < nh, RoundOK P L hl₀ c₀ Dep h)
  (he1 : (L₀ : ℝ≥0∞) * errG gJoin 1 + T ≤ εmax) (he3 : (L₀ : ℝ≥0∞) * errG gC3 3 + T ≤ εmax)

include hst hcard hFh hFr hE hJ hok he1 he3

open Classical in
/-- **One host round with its joins and ends** (step 2): from the invariant at `h` to the invariant at `h + 1`. -/
noncomputable def roundSpec (h : ℕ) (hh : h < nh) (acc : List E2) (hacc : acc.length = h) (c : E2)
    (acts : List (Ride.Rider × E2)) (st : St σ) (hcnt : CntOK (cntAt P L c₀ h) st)
    (hsi : SI (logAt P L lg₀ h) st.d) {γ : Type}
    (K : E2 → E2 × St σ → List (Ride.Rider × E2) → VerifierProgram γ) {Q : γ → List Ev → Prop}
    (hK : ∀ x ec acts', Spec (K x ec acts')
      (fun hist ↦ (CntOK (cntAt P L c₀ (h + 1)) ec.2 ∧ SI (logAt P L lg₀ (h + 1)) ec.2.d) ∧
        Doomed C (RInv P L lg₀ hl₀ Fh Fr DI R (h + 1) (acc ++ [x]) ec.1 acts' ec.2) hist) Q εmax T T) :
    Spec (joins D st (startsAt P L h) c acts >>= fun ja ↦
        roundPolyE2 4 ja.1 none >>= fun msg ↦ e2Sample gC3 >>= fun x ↦
        ends D ja.2 (endingAt P L h) (polyEvalF msg x) (bindPt P L h x st) >>= fun ec ↦ K x ec ja.2)
      (Doomed C (RInv P L lg₀ hl₀ Fh Fr DI R h acc c acts st)) Q εmax T T := by
  have ok := hok h hh
  -- the joins
  refine ((joinsSpecS hst hcard D st Fr (fun q ↦ Fh q acc)
      (fun q ↦ DI (jlog P L h ++ logAt P L lg₀ h) st.d q ∧ HeldOK Fr (hlAt P L hl₀ (h + 1)) st q ∧ R q) he1
      (startsAt P L h) (lvAt P L h) c acts ok.nodup).mono (fun _ hd ↦ hd.mono ?_) (fun _ _ h ↦ h)
      le_rfl le_rfl le_rfl).bind' fun ja ↦ ?_
  swap
  · -- the joiners' claims and the invariant after the joins give the invariant before them
    rintro q ⟨hc, hb, hDI, hH, hR⟩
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
  have hrs : ∀ x ∈ lv'.map (rideAtOf Fr ja.2 st), RideS.RideOK x 1 := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    have hl := ok.left r (ok.ride r hr)
    exact ⟨hFr r st.d, le_rfl, by simp only [rideAtOf]; rw [hcnt r]; omega⟩
  have hFh1 : PlainFamilyF (fun q a ↦ Fh q (acc ++ a)) 3 1 :=
    RideS.plain_le (RideS.plain_shift hFh acc) (by omega)
  refine Spec.congr (p := sumcheckE2 gC3 ja.1 4 (List.replicate 1 none) >>= fun r ↦
      ends D ja.2 (endingAt P L h) r.2 (bindPt P L h (r.1.headD 0) st) >>= fun ec ↦ K (r.1.headD 0) ec ja.2)
    (by simp only [sumcheckE2, List.replicate, bind_assoc, pure_bind, List.headD]) ?_
  refine ((RideS.stretchSpec hst hcard
      (fun q ↦ DI (jlog P L h ++ logAt P L lg₀ h) st.d q ∧ HeldOK Fr (hlAt P L hl₀ (h + 1)) st q ∧ R q)
      hFh1 _ hrs (g := gC3) (by norm_num) he3 1 [] ja.1 (by simp)).mono
    (fun _ hd ↦ hd.mono fun q ⟨hc, hR⟩ ↦ ⟨by
      rw [hc, comb_eq]; simp only [List.append_nil, List.map_map, Sm]; rfl, hR⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun rr ↦ ?_
  by_cases hr1 : rr.1.length = 1
  swap
  · exact Spec.dead.mono (fun _ hp ↦ hr1 hp.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  set x := rr.1.headD 0
  set st' := bindPt P L h x st with hst'
  have hpts : ∀ r ∈ lv', st'.pts r = st.pts r ++ [x] := fun r hr ↦ bindPt_pts_mem (ok.ride r hr)
  -- the ends
  refine ((endsSpecD D Fr DI Dep hE ja.2 (fun q ↦ Fh q (acc ++ [x]) + Sm Fr (lvAt P L (h + 1)) ja.2 st' q)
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
    rw [hc]
    simp only [endSumD_eq_Sm]
    rw [add_assoc, ← Sm_append, Sm_perm Fr (l₁ := lvAt P L (h + 1) ++ (endingAt P L h).map (·.r)) ok.perm,
      comb_eq]
    conv_rhs => rw [e1]
    simp only [List.nil_append, List.map_map, Sm]
    exact congrArg (Fh q (acc ++ [x]) + ·) (congrArg List.sum (List.map_congr_left fun r hr ↦ by
      show muOf ja.2 r * Fr r st.d (st'.pts r) q = muOf ja.2 r * Fr r st.d (st.pts r ++ [x]) q
      rw [hpts r hr]))
  -- the next rounds
  by_cases hk : (ec.2.pts = st'.pts ∧ ec.2.held = st'.held ∧
      (∀ r ∈ lvAt P L (h + 1) ++ hlAt P L hl₀ (h + 1), Fr r ec.2.d = Fr r st'.d) ∧
      SI (logAt P L lg₀ (h + 1)) ec.2.d)
  swap
  · exact Spec.dead.mono (fun _ hp ↦ hk hp.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  refine (hK x ec ja.2).mono (fun _ hp ↦ ⟨⟨fun r ↦ by rw [hk.1]; exact cnt_bindPt hcnt r, hk.2.2.2⟩,
    hp.2.mono fun q ⟨hc, hDI, hH, hR⟩ ↦ ⟨?_, hDI, ?_, hR⟩⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  · rw [hc, Sm_congr Fr (lvAt P L (h + 1)) ja.2 (st := st') (fun r hr ↦ by
      rw [hk.2.2.1 r (List.mem_append_left _ hr), hk.1])]
  · intro r hr
    rw [show st'.held r = ec.2.held r by rw [hk.2.1], hH r hr, hk.2.2.1 r (List.mem_append_right _ hr), hk.1]

open Classical in
/-- **The host rounds `h … h+k−1` with riders** (step 2, by induction over the rounds). -/
noncomputable def roundsSpec : ∀ (k h : ℕ) (acc : List E2) (c : E2) (acts : List (Ride.Rider × E2)) (st : St σ),
    acc.length = h → h + k ≤ nh → CntOK (cntAt P L c₀ h) st → SI (logAt P L lg₀ h) st.d →
    Spec (rideRounds D P L (List.range' h k) c acts st)
      (Doomed C (RInv P L lg₀ hl₀ Fh Fr DI R h acc c acts st))
      (fun res hist ↦ res.1.length = k ∧ (CntOK (cntAt P L c₀ (h + k)) res.2.2.2 ∧
        SI (logAt P L lg₀ (h + k)) res.2.2.2.d) ∧
        Doomed C (RInv P L lg₀ hl₀ Fh Fr DI R (h + k) (acc ++ res.1) res.2.1 res.2.2.1 res.2.2.2) hist)
      εmax T T
  | 0, h, acc, c, acts, st, _, _, hcnt, hsi =>
    (Spec.ret (Post := fun (res : List E2 × E2 × List (Ride.Rider × E2) × St σ) hist ↦ res.1.length = 0 ∧
        (CntOK (cntAt P L c₀ (h + 0)) res.2.2.2 ∧ SI (logAt P L lg₀ (h + 0)) res.2.2.2.d) ∧
        Doomed C (RInv P L lg₀ hl₀ Fh Fr DI R (h + 0) (acc ++ res.1) res.2.1 res.2.2.1 res.2.2.2) hist)
      ([], c, acts, st)).mono (fun _ hd ↦ ⟨rfl, ⟨hcnt, hsi⟩, by simpa using hd⟩) (fun _ _ h ↦ h) le_rfl le_rfl
      le_rfl
  | k + 1, h, acc, c, acts, st, hacc, hk, hcnt, hsi =>
    Spec.congr (by simp only [List.range'_succ, rideRounds]) <|
    roundSpec (hst := hst) (hcard := hcard) (D := D) (P := P) (L := L) (lg₀ := lg₀) (hl₀ := hl₀) (c₀ := c₀)
      (Dep := Dep) (Fh := Fh) (nh := nh) (hFh := hFh) (Fr := Fr) (hFr := hFr) (DI := DI) (R := R) (hE := hE)
      (hJ := hJ) (hok := hok) (he1 := he1) (he3 := he3) (h := h) (hh := by omega) (acc := acc) (hacc := hacc)
      (c := c) (acts := acts) (st := st) (hcnt := hcnt) (hsi := hsi) (fun x ec acts' ↦ rideRounds D P L (List.range' (h + 1) k) ec.1 acts' ec.2 >>= fun res ↦
        pure (x :: res.1, res.2)) fun x ec acts' ↦
      if hc : CntOK (cntAt P L c₀ (h + 1)) ec.2 ∧ SI (logAt P L lg₀ (h + 1)) ec.2.d then
        ((roundsSpec k (h + 1) (acc ++ [x]) ec.1 acts' ec.2 (by simp [hacc]) (by omega) hc.1 hc.2).mono
          (fun _ hp ↦ hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun res ↦
        (Spec.ret (Post := fun (res : List E2 × E2 × List (Ride.Rider × E2) × St σ) hist ↦
            res.1.length = k + 1 ∧ (CntOK (cntAt P L c₀ (h + (k + 1))) res.2.2.2 ∧
              SI (logAt P L lg₀ (h + (k + 1))) res.2.2.2.d) ∧
            Doomed C (RInv P L lg₀ hl₀ Fh Fr DI R (h + (k + 1)) (acc ++ res.1) res.2.1 res.2.2.1 res.2.2.2) hist)
          (x :: res.1, res.2)).mono
          (fun _ hp ↦ ⟨by simp [hp.1], by rw [show h + (k + 1) = h + 1 + k by omega]; exact hp.2.1, by
            rw [show h + (k + 1) = h + 1 + k by omega]
            simpa using hp.2.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
      else Spec.dead.mono (fun _ hp ↦ hc hp.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end Rounds

/-! ## The close with riders in flight -/

/-- The held claims after a close: the claim sent for the first stretch in flight of rider `r`, else the old one
(`closeR`'s update). -/
def heldUpd (ss : List Ride.Stretch) (bs : List E2) (old : Ride.Rider → E2) (r : Ride.Rider) : E2 :=
  match (ss.zip bs).find? (fun p ↦ p.1.r == r) with
  | some p => p.2
  | none => old r

theorem heldUpd_cons_self (s : Ride.Stretch) (ss : List Ride.Stretch) (b : E2) (bs : List E2)
    (old : Ride.Rider → E2) : heldUpd (s :: ss) (b :: bs) old s.r = b := by
  simp only [heldUpd, List.zip_cons_cons, List.find?_cons, beq_self_eq_true]

theorem heldUpd_cons_ne (s : Ride.Stretch) (ss : List Ride.Stretch) (b : E2) (bs : List E2)
    (old : Ride.Rider → E2) {r : Ride.Rider} (h : s.r ≠ r) : heldUpd (s :: ss) (b :: bs) old r = heldUpd ss bs old r := by
  have hb : (s.r == r) = false := beq_false_of_ne h
  simp only [heldUpd, List.zip_cons_cons, List.find?_cons, hb]

/-- **Held claims true give the sent claims true** (riders in flight distinct). -/
theorem claims_of_held {q : β} (mu : Ride.Rider → E2) (G : Ride.Rider → β → E2) (old : Ride.Rider → E2) :
    ∀ (ss : List Ride.Stretch) (bs : List E2), bs.length = ss.length → (ss.map (·.r)).Nodup →
      (∀ r ∈ ss.map (·.r), heldUpd ss bs old r = G r q) →
      RideS.Claims (ss.map fun s ↦ (mu s.r, G s.r)) bs q
  | [], [], _, _, _ => List.Forall₂.nil
  | s :: ss, b :: bs, hl, hnd, hh => by
    have hnd' := List.nodup_cons.1 hnd
    refine List.Forall₂.cons ?_ (claims_of_held mu G old ss bs (by simpa using hl) hnd'.2 fun r hr ↦ ?_)
    · show b = G s.r q
      rw [← heldUpd_cons_self s ss b bs old]
      exact hh s.r (List.mem_cons_self ..)
    · rw [← heldUpd_cons_ne s ss b bs old (fun e : s.r = r ↦ hnd'.1 (by subst e; exact hr))]
      exact hh r (List.mem_cons_of_mem _ hr)
  | [], _ :: _, hl, _, _ => by simp at hl
  | _ :: _, [], hl, _, _ => by simp at hl

open LeanVM.Protocol.KeccakGkr (States Shape afterRoundS statesOfS)
open Lvm.ASM (εS)
open LeanVM.Protocol.EndToEnd.Front

open Classical in
/-- **The close of a host layer with riders in flight** (`tailSpecE2N` with the subtraction rule): from doom of
"the position rounds' end value is the host's `φ` plus `Σ μ·Fr` over the riders in flight" to doom of "the next
claim is true and the held claims of the riders in flight are true". The state's `d` and points are unchanged. -/
noncomputable def closeSpecR [Finite β] (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Tq : β → States) (Pp : ℕ) (claim : KClaim E2) (hshape : ClaimShapeF Pp claim) (s : E2)
    (point : List E2) (hpoint : point.length = Pp + 1) (lv : List E2 × E2) (hlv : lv.1.length = 11)
    (hβ : ((1 : ℕ) : ℝ≥0∞) * errG gC2 2 + T ≤ εS) (P : List Ride.Stretch) (L : ℕ)
    (hnd : ((inflightAt P L).map (·.r)).Nodup)
    (acts : List (Ride.Rider × E2)) (st : St σ) (Fr : Ride.Rider → σ → List E2 → β → E2) :
    Spec (closeR P L acts st claim s point lv)
      (Doomed C (fun q ↦ lv.2 = 1 * phiF (Tq q) Pp s claim.weights point lv.1 +
        ((inflightAt P L).map fun sx ↦ muOf acts sx.r * Fr sx.r st.d (st.pts sx.r) q).sum ∧ R q))
      (fun r h ↦ (ClaimShapeF Pp r.1 ∧ r.2.d = st.d ∧ r.2.pts = st.pts) ∧
        Doomed C (fun q ↦ ClaimTrueF (Tq q) Pp r.1 ∧ HeldOK Fr ((inflightAt P L).map (·.r)) r.2 q ∧ R q) h)
      εS 0 T :=
  (e2ReadsSpec (T := 0) hst (fun q ↦ lv.2 = 1 * phiF (Tq q) Pp s claim.weights point lv.1 +
      ((inflightAt P L).map fun sx ↦ muOf acts sx.r * Fr sx.r st.d (st.pts sx.r) q).sum ∧ R q) zero_le 2).bind'
    fun t ↦
  if ht : t.length = 2 + 1 then
  ((e2ReadsSpecT (T := 0) hst (fun q ↦ lv.2 = 1 * phiF (Tq q) Pp s claim.weights point lv.1 +
      ((inflightAt P L).map fun sx ↦ muOf acts sx.r * Fr sx.r st.d (st.pts sx.r) q).sum ∧ R q) zero_le
      (inflightAt P L).length).mono (fun _ hp ↦ hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun bs ↦
  (Spec.require
    (Post := fun _ h ↦ bs.length = (inflightAt P L).length ∧
      Doomed C (fun q ↦ (t.getD 0 0 = TkF (Tq q) Pp s point 0 lv.1 ∧
        t.getD 1 0 = TkF (Tq q) Pp s point 1 lv.1 ∧ t.getD 2 0 = TkF (Tq q) Pp s point 2 lv.1) ∧
        (RideS.Claims ((inflightAt P L).map fun sx ↦ (muOf acts sx.r, fun q ↦ Fr sx.r st.d (st.pts sx.r) q)) bs q ∧
          R q)) h)
    fun _ hpre hc ↦ ⟨hpre.1, (cross_bsum P L acts (fun r q ↦ Fr r st.d (st.pts r) q)
      (fun q ↦ 1 * phiF (Tq q) Pp s claim.weights point lv.1) R lv.2 bs hpre.2).mono
      fun q ⟨htk, hcl, hR⟩ ↦ ⟨hcl, final_checkFN (Tq q) Pp s claim.weights point lv.1 (lv.2 + bsum P L acts bs) t
        hlv hshape.2.2 htk hc, hR⟩⟩).bind' fun _ ↦
  if hb : bs.length = (inflightAt P L).length then
  ((doomE2SampleSpec (εmax := εS) (T := T) hst hcard _
    (fun b q ↦ t.getD 0 0 + b * (t.getD 1 0 + b * t.getD 2 0) =
      TkF (Tq q) Pp s point 0 lv.1 + b * (TkF (Tq q) Pp s point 1 lv.1 + b * TkF (Tq q) Pp s point 2 lv.1) ∧
      (RideS.Claims ((inflightAt P L).map fun sx ↦ (muOf acts sx.r, fun q ↦ Fr sx.r st.d (st.pts sx.r) q)) bs q ∧
        R q)) (errG gC2 2)
    (fun q hq ↦ by
      by_cases hR : RideS.Claims ((inflightAt P L).map fun sx ↦
          (muOf acts sx.r, fun q ↦ Fr sx.r st.d (st.pts sx.r) q)) bs q ∧ R q
      · exact (avgE_mono fun b ↦ indE_mono fun hb ↦ ⟨hb.1, hb.2.1⟩).trans
          (quad_escapeG (by norm_num) fun h ↦ hq ⟨h, hR⟩)
      · exact (avgE_mono fun b ↦ indE_mono (q := False) fun h ↦ hR h.2.2).trans
          ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)) hβ).mono
    (fun _ hp ↦ hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun b ↦
  (Spec.ret (Post := fun (r : KClaim E2 × St σ) h ↦ (ClaimShapeF Pp r.1 ∧ r.2.d = st.d ∧ r.2.pts = st.pts) ∧
      Doomed C (fun q ↦ ClaimTrueF (Tq q) Pp r.1 ∧ HeldOK Fr ((inflightAt P L).map (·.r)) r.2 q ∧ R q) h)
    ((⟨t.getD 0 0 + b * (t.getD 1 0 + b * t.getD 2 0), instWeightsF s, point,
      linearTransposeF (batchWF lv.1 b)⟩ : KClaim E2), { st with held := heldUpd (inflightAt P L) bs st.held })).mono
    (fun _ hd ↦ ⟨⟨⟨instWeightsF_length s, hpoint, linearTransposeF_length _⟩, rfl, rfl⟩,
      Doomed.mono hd fun q ⟨htrue, hheld, hR⟩ ↦
        ⟨htrue.trans (batch_eqF (Tq q) Pp s point lv.1 hlv b).symm,
          claims_of_held (muOf acts) (fun r q ↦ Fr r st.d (st.pts r) q) st.held (inflightAt P L) bs hb hnd
            (fun r hr ↦ hheld r hr), hR⟩⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hb hp.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ ht hp.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

open Classical in
/-- **A host layer `L ≠ 0` with riders** (`layerSpec6` with `rideRounds` and `closeR`): from doom of "the claim
holds of the states after the round, the driver invariant at log `lg₀`, the held claims of `hl₀`" to doom of "the
next claim holds, the driver invariant at the layer's log, the held claims of the riders in flight". -/
noncomputable def layerSpecR [Finite β] (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Tq : β → States) (Pp : ℕ) (claim : KClaim E2) (hshape : ClaimShapeF Pp claim)
    (hβ : ((1 : ℕ) : ℝ≥0∞) * errG gC2 2 + T ≤ εS)
    (D : Driver σ) (P : List Ride.Stretch) (L : ℕ) (hL : L ≠ 0) (lg₀ : List LogE) (hl₀ : List Ride.Rider)
    (c₀ : Ride.Rider → ℕ) (Dep : Ride.Rider → Ride.Rider → Prop)
    (Fr : Ride.Rider → σ → List E2 → β → E2) (hFr : ∀ r d, PlainFamilyF (fun q l ↦ Fr r d l q) 3 r.len)
    (DI : List LogE → σ → β → Prop) {SI : List LogE → σ → Prop} (hE : EndOKD D C Fr DI SI Dep εS 0)
    (hJ : JoinOKD D Fr DI SI)
    (hok : ∀ h < 11, RoundOK P L hl₀ c₀ Dep h)
    (hhl : hlAt P L hl₀ 11 = []) (hinf : (lvAt P L 11).Perm ((inflightAt P L).map (·.r)))
    (hnd : ((inflightAt P L).map (·.r)).Nodup)
    (he1 : ((1 : ℕ) : ℝ≥0∞) * errG gJoin 1 + 0 ≤ εS) (st : St σ) (hcnt : CntOK c₀ st) (hsi : SI lg₀ st.d) :
    Spec (layerR D P (Pp + 5) L claim st)
      (Doomed C (fun q ↦ ClaimTrueF (afterRoundS Shape.tape (Tq q) L) Pp claim ∧ DI lg₀ st.d q ∧
        HeldOK Fr hl₀ st q ∧ R q))
      (fun r h ↦ (ClaimShapeF Pp r.1 ∧ CntOK (cntAt P L c₀ 11) r.2 ∧ SI (logAt P L lg₀ 11) r.2.d) ∧
        Doomed C (fun q ↦ ClaimTrueF (Tq q) Pp r.1 ∧ DI (logAt P L lg₀ 11) r.2.d q ∧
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
      Spec.congr (p := rideRounds D P L (List.range' 0 11) res.1 [] st >>= fun rr ↦
          closeR P L rr.2.2.1 rr.2.2.2 claim s res.2 (rr.1, rr.2.1))
        (by rw [if_neg hL, List.range_eq_range']) <|
      ((roundsSpec (hst := hst) (hcard := hcard) (D := D) (P := P) (L := L) (lg₀ := lg₀) (hl₀ := hl₀)
          (c₀ := c₀) (Dep := Dep) (Fh := fun q acc ↦ FXF (Tq q) Pp s claim.weights res.2 1 acc) (nh := 11)
          (hFh := FXF_plainFamily Pp s claim.weights Tq res.2 1) (Fr := Fr) (hFr := hFr) (DI := DI) (R := R)
          (hE := hE) (hJ := hJ) (hok := hok) (he1 := he1) (he3 := errG_c3)
          11 0 [] res.1 [] st rfl (by norm_num) hcnt hsi).mono
        (fun _ (hd : res.2.length = claim.point.length ∧ Doomed C _ _) ↦ Doomed.mono hd.2
          fun q ⟨hv, hdi, hheld, hR⟩ ↦ ⟨by
            rw [hv]
            beta_reduce
            rw [show Sm Fr (lvAt P L 0) [] st q = 0 from rfl, add_zero, FXF_nil, List.nil_append,
              FPF_full _ _ _ _ _ _ hshape.2.1 hres, one_mul], hdi, hheld, hR⟩)
        (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun rr ↦
      if hrr : rr.1.length = 11 ∧ CntOK (cntAt P L c₀ 11) rr.2.2.2 ∧ SI (logAt P L lg₀ 11) rr.2.2.2.d then
        ((closeSpecR hst hcard (fun q ↦ DI (logAt P L lg₀ 11) rr.2.2.2.d q ∧ R q) Tq Pp claim hshape s res.2 hres
            (rr.1, rr.2.1) hrr.1 hβ P L hnd rr.2.2.1 rr.2.2.2 Fr).mono
          (fun _ hp ↦ by
            obtain ⟨_, _, hd⟩ := hp
            rw [Nat.zero_add, List.nil_append] at hd
            exact hd.mono fun q ⟨hc, hdi, hR⟩ ↦ by
              have hc' : rr.2.1 = 1 * phiF (Tq q) Pp s claim.weights res.2 rr.1 +
                  ((inflightAt P L).map fun sx ↦ muOf rr.2.2.1 sx.r * Fr sx.r rr.2.2.2.d (rr.2.2.2.pts sx.r) q).sum :=
                hc
              refine ⟨hc'.trans ?_, hdi, fun r hr ↦ absurd hr (by rw [hhl]; simp), hR⟩
              beta_reduce
              rw [FXF_full _ _ _ _ _ _ _ hrr.1, Sm_perm Fr hinf, ← endSumD_eq_Sm]
              try rfl)
          (fun r _ hp ↦ ⟨⟨hp.1.1, fun r' ↦ by rw [hp.1.2.2]; exact hrr.2.1 r', by rw [hp.1.2.1]; exact hrr.2.2⟩,
            hp.2.mono fun q ⟨hct, hdi, hheld, hR⟩ ↦ ⟨hct, hheld, by rw [← hp.1.2.1]; exact hdi, hR⟩⟩)
          le_rfl le_rfl le_rfl)
      else Spec.dead.mono (fun _ hp ↦ hrr ⟨hp.1, hp.2.1.1, hp.2.1.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ h ↦ hres (h.1.trans hshape.2.1)) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ h ↦ hlen h.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

open Classical in
/-- **Layer 0 with riders** (`layerSpec6K` with `rideRounds` on rounds 0–7, the three vacuous rounds, `closeR`).
The vacuous rounds keep the claim; the host family is unchanged by them (`FXF_vacuous3`), the riders bind no
challenge there. -/
noncomputable def layerSpecRK [Finite β] (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Tq : β → States) (Pp : ℕ) (claim : KClaim E2) (hshape : ClaimShapeF Pp claim)
    (hlow : ∀ j, 256 ≤ j → claim.weights.getD j 0 = 0)
    (hβ : ((1 : ℕ) : ℝ≥0∞) * errG gC2 2 + T ≤ εS)
    (D : Driver σ) (P : List Ride.Stretch) (lg₀ : List LogE) (hl₀ : List Ride.Rider)
    (c₀ : Ride.Rider → ℕ) (Dep : Ride.Rider → Ride.Rider → Prop)
    (Fr : Ride.Rider → σ → List E2 → β → E2) (hFr : ∀ r d, PlainFamilyF (fun q l ↦ Fr r d l q) 3 r.len)
    (DI : List LogE → σ → β → Prop) {SI : List LogE → σ → Prop} (hE : EndOKD D C Fr DI SI Dep εS 0)
    (hJ : JoinOKD D Fr DI SI)
    (hok : ∀ h < 8, RoundOK P 0 hl₀ c₀ Dep h)
    (hhl : hlAt P 0 hl₀ 8 = []) (hinf : (lvAt P 0 8).Perm ((inflightAt P 0).map (·.r)))
    (hnd : ((inflightAt P 0).map (·.r)).Nodup)
    (he1 : ((1 : ℕ) : ℝ≥0∞) * errG gJoin 1 + 0 ≤ εS) (st : St σ) (hcnt : CntOK c₀ st) (hsi : SI lg₀ st.d) :
    Spec (layerR D P (Pp + 5) 0 claim st)
      (Doomed C (fun q ↦ ClaimTrueF (afterRoundS Shape.tape (Tq q) 0) Pp claim ∧ DI lg₀ st.d q ∧
        HeldOK Fr hl₀ st q ∧ R q))
      (fun r h ↦ (ClaimShapeF Pp r.1 ∧ CntOK (cntAt P 0 c₀ 8) r.2 ∧ SI (logAt P 0 lg₀ 8) r.2.d) ∧
        Doomed C (fun q ↦ ClaimTrueF (Tq q) Pp r.1 ∧ DI (logAt P 0 lg₀ 8) r.2.d q ∧
          HeldOK Fr ((inflightAt P 0).map (·.r)) r.2 q ∧ R q) h) εS 0 T :=
  (e2ReadsSpec (T := 0) hst _ zero_le 46).bind' fun product ↦
  (Spec.require
    (Pre := fun h ↦ product.length = 46 + 1 ∧
      Doomed C (fun q ↦ ClaimTrueF (afterRoundS Shape.tape (Tq q) 0) Pp claim ∧ DI lg₀ st.d q ∧
        HeldOK Fr hl₀ st q ∧ R q) h)
    (Post := fun _ h ↦ product.length = 47 ∧ Doomed C (fun q ↦ (∀ c < 47, product.getD c 0 =
      (GpolyF (Tq q) Pp claim.point claim.weights).coeff c) ∧ (DI lg₀ st.d q ∧ HeldOK Fr hl₀ st q ∧ R q)) h)
    fun _ hpre hc ↦ ⟨hpre.1, Doomed.mono hpre.2 fun q ⟨hG, hR⟩ ↦
      ⟨product_checkF Shape.tape_ok (Tq q) 0 Pp claim hshape product hG hc, hR⟩⟩).bind' fun _ ↦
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
      Spec.congr (p := (rideRounds D P 0 (List.range' 0 8) res.1 [] st >>= fun rr ↦
          vacRoundsE2 gC3 rr.2.1 4 3 >>= fun v ↦ pure (rr.1 ++ v.1, v.2, rr.2.2.1, rr.2.2.2)) >>= fun rr ↦
          closeR P 0 rr.2.2.1 rr.2.2.2 claim s res.2 (rr.1, rr.2.1))
        (by rw [if_pos rfl, List.range_eq_range']) <|
      (((roundsSpec (hst := hst) (hcard := hcard) (D := D) (P := P) (L := 0) (lg₀ := lg₀) (hl₀ := hl₀)
          (c₀ := c₀) (Dep := Dep) (Fh := fun q acc ↦ FXF (Tq q) Pp s claim.weights res.2 1 acc) (nh := 8)
          (hFh := RideS.plain_le (FXF_plainFamily Pp s claim.weights Tq res.2 1) (by norm_num)) (Fr := Fr)
          (hFr := hFr) (DI := DI) (R := R) (hE := hE) (hJ := hJ) (hok := hok) (he1 := he1) (he3 := errG_c3)
          8 0 [] res.1 [] st rfl (by norm_num) hcnt hsi).mono
        (fun _ (hd : res.2.length = claim.point.length ∧ Doomed C _ _) ↦ Doomed.mono hd.2
          fun q ⟨hv, hdi, hheld, hR⟩ ↦ ⟨by
            rw [hv]
            beta_reduce
            rw [show Sm Fr (lvAt P 0 0) [] st q = 0 from rfl, add_zero, FXF_nil, List.nil_append,
              FPF_full _ _ _ _ _ _ hshape.2.1 hres, one_mul], hdi, hheld, hR⟩)
        (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun rr ↦
      if hrr : rr.1.length = 8 ∧ CntOK (cntAt P 0 c₀ 8) rr.2.2.2 ∧ SI (logAt P 0 lg₀ 8) rr.2.2.2.d then
        ((vacRoundsSpec (T := 0) hst hcard
            (RInv P 0 lg₀ hl₀ (fun q acc ↦ FXF (Tq q) Pp s claim.weights res.2 1 acc) Fr DI R (0 + 8) ([] ++ rr.1)
              rr.2.1 rr.2.2.1 rr.2.2.2) (count := 4) (by norm_num) (g := gC3) zero_le 3 rr.2.1).mono
          (fun _ hp ↦ hp.2.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun v ↦
        (Spec.ret (Post := fun (rr' : List E2 × E2 × List (Ride.Rider × E2) × St σ) h ↦
            rr'.1.length = 11 ∧ (CntOK (cntAt P 0 c₀ 8) rr'.2.2.2 ∧ SI (logAt P 0 lg₀ 8) rr'.2.2.2.d) ∧
            Doomed C (fun q ↦ rr'.2.1 = FXF (Tq q) Pp s claim.weights res.2 1 rr'.1 +
              Sm Fr (lvAt P 0 8) rr'.2.2.1 rr'.2.2.2 q ∧ DI (logAt P 0 lg₀ 8) rr'.2.2.2.d q ∧
              HeldOK Fr (hlAt P 0 hl₀ 8) rr'.2.2.2 q ∧ R q) h)
          (rr.1 ++ v.1, v.2, rr.2.2.1, rr.2.2.2)).mono
          (fun _ hp ↦ by
            obtain ⟨hv, hd⟩ := hp
            subst hv
            refine ⟨by simp [hrr.1], hrr.2, hd.mono fun q ⟨hc, hdi, hheld, hR⟩ ↦ ⟨?_, hdi, hheld, hR⟩⟩
            rw [hc]
            beta_reduce
            rw [List.nil_append, show List.replicate 3 (0 : E2) = [0, 0, 0] from rfl,
              ← FXF_vacuous3 (Tq q) Pp s claim.weights hlow res.2 1 rr.1 hrr.1]
            try rfl)
          (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
      else Spec.dead.mono (fun _ hp ↦ hrr ⟨hp.1, hp.2.1.1, hp.2.1.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun rr ↦
      if hrr : rr.1.length = 11 ∧ CntOK (cntAt P 0 c₀ 8) rr.2.2.2 ∧ SI (logAt P 0 lg₀ 8) rr.2.2.2.d then
        ((closeSpecR hst hcard (fun q ↦ DI (logAt P 0 lg₀ 8) rr.2.2.2.d q ∧ R q) Tq Pp claim hshape s res.2 hres
            (rr.1, rr.2.1) hrr.1 hβ P 0 hnd rr.2.2.1 rr.2.2.2 Fr).mono
          (fun _ hp ↦ hp.2.2.mono fun q ⟨hc, hdi, hR⟩ ↦ by
              have hc' : rr.2.1 = 1 * phiF (Tq q) Pp s claim.weights res.2 rr.1 +
                  ((inflightAt P 0).map fun sx ↦ muOf rr.2.2.1 sx.r * Fr sx.r rr.2.2.2.d (rr.2.2.2.pts sx.r) q).sum :=
                hc
              refine ⟨hc'.trans ?_, hdi, fun r hr ↦ absurd hr (by rw [hhl]; simp), hR⟩
              rw [FXF_full _ _ _ _ _ _ _ hrr.1, Sm_perm Fr hinf, ← endSumD_eq_Sm]
              try rfl)
          (fun r _ hp ↦ ⟨⟨hp.1.1, fun r' ↦ by rw [hp.1.2.2]; exact hrr.2.1 r', by rw [hp.1.2.1]; exact hrr.2.2⟩,
            hp.2.mono fun q ⟨hct, hdi, hheld, hR⟩ ↦ ⟨hct, hheld, by rw [← hp.1.2.1]; exact hdi, hR⟩⟩)
          le_rfl le_rfl le_rfl)
      else Spec.dead.mono (fun _ hp ↦ hrr ⟨hp.1, hp.2.1.1, hp.2.1.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ h ↦ hres (h.1.trans hshape.2.1)) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ h ↦ hlen h.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

#print axioms roundsSpec
#print axioms closeSpecR
#print axioms layerSpecR
#print axioms layerSpecRK

end Lvm6.K.RideP
