-- New for M-c3t (C7 stage 2, package 3, item C, first part): the fast twin of the rider steps of the tree phase
-- hosting riders (`Lvm6RideProg`): joins, ends, the host's challenge bound into the riders' points, the position
-- rounds with riders; for any fast driver that is a twin of the specification driver.
import Lvm6RideProg
import Lvm6VTwL

/-!
# Fast twins of the rider steps

* `DriverF` (the riders' phases in the fast form), `StF`, `StF.dec`, `DriverTwin` (the three obligations a fast
  driver meets: its preamble, start claims and end programs are twins of the specification driver's).
* `fJoins`/`tw_joins`, `fEnds`/`tw_ends` (`muOf_dec`), `fBindPt`/`dec_bindPt`, **`fRideRounds`/`tw_rideRounds`**.
* `fBsum`/`bsum_dec`, `heldOfF`/`held_dec`: the parts of the close with riders that are not today's layer tail.
-/

set_option autoImplicit false

namespace Lvm6.K.RideP

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open RecursionFast Lvm Lvm.E2V Lvm6.KPack Lvm6.V

/-- The riders' phases in the fast form (`Driver` with `FE2` values). -/
structure DriverF (σF : Type) where
  pre : VF σF
  start : Ride.Rider → σF → FE2
  endP : Ride.Rider → List FE2 → σF → VF (FE2 × σF)

structure StF (σF : Type) where
  d : σF
  pts : Ride.Rider → List FE2
  held : Ride.Rider → FE2

variable {σ σF : Type}

def StF.dec (dd : σF → σ) (st : StF σF) : St σ :=
  ⟨dd st.d, fun r => (st.pts r).map FE2.toE2, fun r => FE2.toE2 (st.held r)⟩

/-- **A fast driver that is a twin of `D`** under the state decoding `dd`. -/
structure DriverTwin (D : Driver σ) (DF : DriverF σF) (dd : σF → σ) : Prop where
  pre : TwinF dd D.pre DF.pre
  start : ∀ r s, D.start r (dd s) = FE2.toE2 (DF.start r s)
  endP : ∀ r xs s, TwinF (fun p : FE2 × σF => (FE2.toE2 p.1, dd p.2)) (D.endP r (xs.map FE2.toE2) (dd s))
    (DF.endP r xs s)

def actsD (acts : List (Ride.Rider × FE2)) : List (Ride.Rider × E2) := acts.map fun a => (a.1, FE2.toE2 a.2)

def muOfF (acts : List (Ride.Rider × FE2)) (r : Ride.Rider) : FE2 :=
  ((acts.find? fun a => a.1 == r).map (·.2)).getD 0

theorem muOf_dec (acts : List (Ride.Rider × FE2)) (r : Ride.Rider) :
    muOf (actsD acts) r = FE2.toE2 (muOfF acts r) := by
  induction acts with
  | nil => simp [muOf, muOfF, actsD, toE2_zero']
  | cons a as ih =>
    cases hb : (a.1 == r)
    · simpa [muOf, muOfF, actsD, List.find?_cons, hb] using ih
    · simp [muOf, muOfF, actsD, List.find?_cons, hb]

/-! ## Joins and ends -/

def fJoins (DF : DriverF σF) (st : StF σF) :
    List Ride.Stretch → FE2 → List (Ride.Rider × FE2) → VF (FE2 × List (Ride.Rider × FE2))
  | [], c, acts => VF.pure (c, acts)
  | s :: ss, c, acts => VF.bind (fE2Sample gJoin) fun μ =>
      fJoins DF st ss (c + μ * (if s.k₀ = 0 then DF.start s.r st.d else st.held s.r)) ((s.r, μ) :: acts)

theorem tw_joins {D : Driver σ} {DF : DriverF σF} {dd : σF → σ} (hD : DriverTwin D DF dd) (st : StF σF) :
    ∀ (ss : List Ride.Stretch) (c : FE2) (acts : List (Ride.Rider × FE2)),
    TwinF (fun r : FE2 × List (Ride.Rider × FE2) => (FE2.toE2 r.1, actsD r.2))
      (joins D (st.dec dd) ss (FE2.toE2 c) (actsD acts)) (fJoins DF st ss c acts)
  | [], _, _ => tw_pure rfl
  | s :: ss, c, acts => by
    refine tw_bind (tw_e2Sample gJoin) fun μ => ?_
    have e : FE2.toE2 c + FE2.toE2 μ * (if s.k₀ = 0 then D.start s.r (dd st.d) else FE2.toE2 (st.held s.r)) =
        FE2.toE2 (c + μ * (if s.k₀ = 0 then DF.start s.r st.d else st.held s.r)) := by
      split <;> simp only [toE2_add', toE2_mul', hD.start]
    show TwinF _ (joins D (st.dec dd) ss (FE2.toE2 c + FE2.toE2 μ *
      (if s.k₀ = 0 then D.start s.r (dd st.d) else FE2.toE2 (st.held s.r))) ((s.r, FE2.toE2 μ) :: actsD acts)) _
    rw [e]
    exact tw_joins hD st ss _ ((s.r, μ) :: acts)

def fEnds (DF : DriverF σF) (acts : List (Ride.Rider × FE2)) :
    List Ride.Stretch → FE2 → StF σF → VF (FE2 × StF σF)
  | [], c, st => VF.pure (c, st)
  | s :: ss, c, st => VF.bind (DF.endP s.r (st.pts s.r) st.d) fun ed =>
      fEnds DF acts ss (c + muOfF acts s.r * ed.1) { st with d := ed.2 }

theorem tw_ends {D : Driver σ} {DF : DriverF σF} {dd : σF → σ} (hD : DriverTwin D DF dd)
    (acts : List (Ride.Rider × FE2)) :
    ∀ (ss : List Ride.Stretch) (c : FE2) (st : StF σF),
    TwinF (fun r : FE2 × StF σF => (FE2.toE2 r.1, r.2.dec dd))
      (ends D (actsD acts) ss (FE2.toE2 c) (st.dec dd)) (fEnds DF acts ss c st)
  | [], _, _ => tw_pure rfl
  | s :: ss, c, st => by
    refine tw_bind (hD.endP s.r (st.pts s.r) st.d) fun ed => ?_
    show TwinF _ (ends D (actsD acts) ss (FE2.toE2 c + muOf (actsD acts) s.r * FE2.toE2 ed.1)
      (StF.dec dd { st with d := ed.2 })) _
    rw [muOf_dec, ← toE2_mul', ← toE2_add']
    exact tw_ends hD acts ss _ _

/-! ## The position rounds with riders -/

def fBindPt (P : List Ride.Stretch) (L h : ℕ) (x : FE2) (st : StF σF) : StF σF :=
  { st with pts := fun r => if (Ride.ridersAt P L h).any (fun rk => rk.1 == r) then st.pts r ++ [x] else st.pts r }

theorem dec_bindPt (dd : σF → σ) (P : List Ride.Stretch) (L h : ℕ) (x : FE2) (st : StF σF) :
    (fBindPt P L h x st).dec dd = bindPt P L h (FE2.toE2 x) (st.dec dd) := by
  unfold StF.dec fBindPt bindPt
  congr 1
  funext r
  split <;> simp_all

def fRideRounds (DF : DriverF σF) (P : List Ride.Stretch) (L : ℕ) :
    List ℕ → FE2 → List (Ride.Rider × FE2) → StF σF →
      VF (List FE2 × FE2 × List (Ride.Rider × FE2) × StF σF)
  | [], c, acts, st => VF.pure ([], c, acts, st)
  | h :: hs, c, acts, st =>
    VF.bind (fJoins DF st (startsAt P L h) c acts) fun ja =>
    VF.bind (fRoundPoly 4 ja.1 none) fun msg => VF.bind (fE2Sample gC3) fun x =>
    VF.bind (fEnds DF ja.2 (endingAt P L h) (polyEvalF msg x) (fBindPt P L h x st)) fun ec =>
    VF.bind (fRideRounds DF P L hs ec.1 ja.2 ec.2) fun res => VF.pure (x :: res.1, res.2)

/-- The decoding of the position rounds' result. -/
def rrD (dd : σF → σ) (r : List FE2 × FE2 × List (Ride.Rider × FE2) × StF σF) :
    List E2 × E2 × List (Ride.Rider × E2) × St σ :=
  (r.1.map FE2.toE2, FE2.toE2 r.2.1, actsD r.2.2.1, r.2.2.2.dec dd)

/-- **The fast position rounds of a host layer with riders.** -/
theorem tw_rideRounds {D : Driver σ} {DF : DriverF σF} {dd : σF → σ} (hD : DriverTwin D DF dd)
    (P : List Ride.Stretch) (L : ℕ) :
    ∀ (hs : List ℕ) (c : FE2) (acts : List (Ride.Rider × FE2)) (st : StF σF),
    TwinF (rrD dd) (rideRounds D P L hs (FE2.toE2 c) (actsD acts) (st.dec dd)) (fRideRounds DF P L hs c acts st)
  | [], _, _, _ => tw_pure rfl
  | h :: hs, c, acts, st => by
    refine tw_bind (tw_joins hD st (startsAt P L h) c acts) fun ja => ?_
    refine tw_bind (tw_roundPoly 4 ja.1 none) fun msg => ?_
    refine tw_bind (tw_e2Sample gC3) fun x => ?_
    show TwinF _ (ends D (actsD ja.2) (endingAt P L h) (polyEvalF (msg.map FE2.toE2) (FE2.toE2 x))
      (bindPt P L h (FE2.toE2 x) (st.dec dd)) >>= fun ec =>
        rideRounds D P L hs ec.1 (actsD ja.2) ec.2 >>= fun res => pure (FE2.toE2 x :: res.1, res.2)) _
    rw [← toE2_polyEvalF, ← dec_bindPt]
    refine tw_bind (tw_ends hD ja.2 _ _ _) fun ec => ?_
    refine tw_bind (tw_rideRounds hD P L hs ec.1 ja.2 ec.2) fun res => tw_pure rfl

/-! ## The close's rider parts -/

def fBsum (P : List Ride.Stretch) (L : ℕ) (acts : List (Ride.Rider × FE2)) (bs : List FE2) : FE2 :=
  (List.zipWith (fun (sx : Ride.Stretch) b => muOfF acts sx.r * b) (inflightAt P L) bs).sum

theorem bsum_dec (P : List Ride.Stretch) (L : ℕ) (acts : List (Ride.Rider × FE2)) (bs : List FE2) :
    bsum P L (actsD acts) (bs.map FE2.toE2) = FE2.toE2 (fBsum P L acts bs) := by
  unfold bsum fBsum
  generalize inflightAt P L = xs
  induction xs generalizing bs with
  | nil => simp [toE2_zero']
  | cons sx xs ih =>
    cases bs with
    | nil => simp [toE2_zero']
    | cons b bs =>
      simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons]
      rw [ih bs, toE2_add', toE2_mul', muOf_dec]

/-- The held claims after a close: the claims read for the riders in flight, the others unchanged. -/
def heldOfF (P : List Ride.Stretch) (L : ℕ) (held : Ride.Rider → FE2) (bs : List FE2) (r : Ride.Rider) : FE2 :=
  match ((inflightAt P L).zip bs).find? (fun p => p.1.r == r) with
  | some p => p.2
  | none => held r

theorem held_dec (P : List Ride.Stretch) (L : ℕ) (held : Ride.Rider → FE2) (bs : List FE2) (r : Ride.Rider) :
    (match ((inflightAt P L).zip (bs.map FE2.toE2)).find? (fun p => p.1.r == r) with
      | some p => p.2
      | none => FE2.toE2 (held r)) = FE2.toE2 (heldOfF P L held bs r) := by
  unfold heldOfF
  generalize inflightAt P L = xs
  induction xs generalizing bs with
  | nil => simp
  | cons sx xs ih =>
    cases bs with
    | nil => simp
    | cons b bs =>
      cases hb : (sx.r == r)
      · simpa [List.find?_cons, hb] using ih bs
      · simp [List.find?_cons, hb]

end Lvm6.K.RideP
