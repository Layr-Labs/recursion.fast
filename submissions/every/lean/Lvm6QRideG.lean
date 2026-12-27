-- New for M-c5 (C7 stage 2, package 5): the recursion circuit's gadgets for the tree phase with riders, generic
-- over the riders' driver: joins (G1), ends (G3, generic), host rounds with riders (G2).
import Lvm6QKLay
import Lvm6QKTree
import Lvm6RideDrv

/-!
# Gadgets of the tree phase with riders (generic part)

The plain (Lean-side) program is `Lvm6.K.RideP.treeProgR D P κ` (`Lvm6RideProg.lean`), generic over a `Driver σ`. The gadgets
here are generic in the same way, over a circuit driver `DriverG τ` (start-claim gadgets, end gadgets) and a
representation `DR M dC d` of the driver state:

* **`joinsG`** (G1): per stretch one `G 1` lane pair; `c ← μ·b + c` with `μ` the answer's cell and `b` the rider's
  start claim (`DG.startG`) or its held cell. **`joinsG_runs`** re-executes `RideP.joins`.
* **`endsG`** (G3, generic): per ending stretch the end gadget `DG.endG`, then `c ← μ·endF + c` (`muOfC`: the join
  scalar's cell). **`endsG_runs`** re-executes `RideP.ends`, given each end gadget's statement (`EndHyp`).
* **`roundG`**, **`roundsG`** (G2): joins, today's host round `sc4Round` (unchanged), the challenge cell bound into
  every rider of the round (`bindPtC`: the same cell, no row), the ends. **`roundsG_runs`** re-executes
  `RideP.rideRounds`.

The accumulator deferral (`directions/M-c3b/GADGETS.md`, "changed by M-c5"): end gadgets give a circuit-only
invariant `DC M dC` unconditionally and their `Runs` under a fixed `Ok : Prop`; every statement here carries both.
-/

set_option autoImplicit false

namespace Lvm6.QR

open LeanVM.Parameters (E2)
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.K Lvm6.KPack Lvm6.QK
open Lvm6 (Item rep rnd)

variable {σ τ : Type} {c : Ctx} {M : Mem}

theorem hs_forall {α ι : Type} {g : BM α} {R : ι → Prop} {Q : ι → α → Prop}
    (h : ∀ i, R i → Hs c M g (Q i)) : Hs c M g fun o ↦ ∀ i, R i → Q i o :=
  fun p hh i hi ↦ h i hi p hh

/-! ## Cells of the riders' state -/

/-- **The circuit side of a driver**: each sub-chain's start claim from the driver cells (`z` a zero cell), each
sub-chain's end gadget (its challenge cells, the driver cells, its first lane, the gate). -/
structure DriverG (τ : Type) where
  startG : Ride.Rider → τ → C2 → BM C2
  endG : Ride.Rider → List C2 → τ → ℕ → Cell → BM (C2 × τ)

/-- The riders' state in cells (`RideP.St`). -/
structure StC (τ : Type) where
  d : τ
  pts : Ride.Rider → List C2
  held : Ride.Rider → C2

/-- **The cells represent the riders' state.** -/
def StRep (DR : Mem → τ → σ → Prop) (M : Mem) (o : StC τ) (st : RideP.St σ) : Prop :=
  DR M o.d st.d ∧ (∀ r, (o.pts r).map (ev2 M) = st.pts r) ∧ ∀ r, ev2 M (o.held r) = st.held r

/-- The join scalars' values. -/
def actsV (M : Mem) (actsC : List (Ride.Rider × C2)) : List (Ride.Rider × E2) :=
  actsC.map fun p ↦ (p.1, ev2 M p.2)

/-- **The cells represent the join scalars** (GADGETS.md's `ActsRep`). -/
def ActsRep (M : Mem) (actsC : List (Ride.Rider × C2)) (acts : List (Ride.Rider × E2)) : Prop :=
  actsV M actsC = acts

/-- A rider's join scalar cell (the zero cell if it has none). -/
def muOfC (z : C2) (actsC : List (Ride.Rider × C2)) (r : Ride.Rider) : C2 :=
  ((actsC.find? fun a ↦ a.1 == r).map (·.2)).getD z

theorem ev2_muOfC {z : C2} (hz : ev2 M z = 0) (r : Ride.Rider) : ∀ actsC : List (Ride.Rider × C2),
    ev2 M (muOfC z actsC r) = RideP.muOf (actsV M actsC) r
  | [] => by simp [muOfC, RideP.muOf, actsV, hz]
  | p :: ps => by
    have ih := ev2_muOfC hz r ps
    by_cases hp : p.1 = r
    · simp [muOfC, RideP.muOf, actsV, List.find?_cons, hp]
    · simp only [muOfC, RideP.muOf, actsV] at ih
      simpa [muOfC, RideP.muOf, actsV, List.find?_cons, hp] using ih

/-! ## G1: joins -/

/-- **The joins before a host round** from lane `a`: one `G 1` per stretch, `c ← μ·b + c`. -/
def joinsG (DG : DriverG τ) (z : C2) (stC : StC τ) :
    List Ride.Stretch → ℕ → C2 → List (Ride.Rider × C2) → BM (C2 × List (Ride.Rider × C2))
  | [], _, cC, actsC => pure (cC, actsC)
  | s :: ss, a, cC, actsC =>
    (if s.k₀ = 0 then DG.startG s.r stC.d z else pure (stC.held s.r)) >>= fun b ↦
    g2Mul (ld2 (a + 1)) b cC >>= fun c' ↦ joinsG DG z stC ss (a + 10) c' ((s.r, ld2 (a + 1)) :: actsC)

/-- The statement of the start gadgets. -/
def StartHyp (D : RideP.Driver σ) (DG : DriverG τ) (DR : Mem → τ → σ → Prop) (c : Ctx) (M : Mem) (z : C2) : Prop :=
  ∀ r dC d, DR M dC d → Hs c M (DG.startG r dC z) fun o ↦ ev2 M o = D.start r d

/-- **G1: the joins gadget re-executes `joins`.** -/
theorem joinsG_runs (D : RideP.Driver σ) (DG : DriverG τ) (DR : Mem → τ → σ → Prop) {z : C2}
    (hStart : StartHyp D DG DR c M z) (stC : StC τ) (st : RideP.St σ) (hst : StRep DR M stC st) :
    ∀ (ss : List Ride.Stretch) (a : ℕ) (cC : C2) (actsC : List (Ride.Rider × C2)),
    Hs c M (joinsG DG z stC ss a cC actsC) fun o ↦
      Runs M (layItems (ss.map fun _ ↦ (.G 1 : Item)) a) (RideP.joins D st ss (ev2 M cC) (actsV M actsC))
        (fun res ↦ ev2 M o.1 = res.1 ∧ actsV M o.2 = res.2)
  | [], _, _, _ => hs_pure (runs_pure ⟨rfl, rfl⟩)
  | s :: ss, a, cC, actsC => by
    have hb : Hs c M (if s.k₀ = 0 then DG.startG s.r stC.d z else pure (stC.held s.r)) fun b ↦
        ev2 M b = if s.k₀ = 0 then D.start s.r st.d else st.held s.r := by
      split_ifs
      · exact hStart s.r stC.d st.d hst.1
      · exact hs_pure (hst.2.2 s.r)
    simp only [joinsG]
    refine hs_bind hb fun b hb' ↦ hs_bind (hs2_mul _ _ _) fun c' hc' ↦
      hs_mono (joinsG_runs D DG DR hStart stC st hst ss (a + 10) c' _) fun o ho ↦ ?_
    show Runs M ([LEv.k a, LEv.d (a + 1) 1] ++ layItems (ss.map fun _ ↦ (.G 1 : Item)) (a + 10)) _ _
    simp only [RideP.joins]
    refine runs_bind (runs_e2Sample M (by norm_num) a) fun μ hμ ↦ ?_
    subst hμ
    have e : ev2 M cC + ev2 M (ld2 (a + 1)) * (if s.k₀ = 0 then D.start s.r st.d else st.held s.r) =
        ev2 M c' := by
      rw [hc', ← hb']
      ring
    beta_reduce
    rw [e]
    exact ho

/-- G1 in GADGETS.md's form (inputs represented, gate on). -/
theorem joinsG_har (D : RideP.Driver σ) (DG : DriverG τ) (DR : Mem → τ → σ → Prop) {z : C2}
    (hStart : StartHyp D DG DR c M z) (ss : List Ride.Stretch) (a : ℕ) (cC : C2)
    (actsC : List (Ride.Rider × C2)) (stC : StC τ) (cv : E2) (acts : List (Ride.Rider × E2)) (st : RideP.St σ)
    (hc : ev2 M cC = cv) (ha : ActsRep M actsC acts) (hs : StRep DR M stC st) :
    HsA c M (joinsG DG z stC ss a cC actsC) fun o ↦
      Runs M (layItems (ss.map fun _ ↦ (.G 1 : Item)) a) (RideP.joins D st ss cv acts)
        (fun res ↦ ev2 M o.1 = res.1 ∧ ActsRep M o.2 res.2) := by
  unfold ActsRep at ha
  subst hc ha
  exact hsA_of_hs (joinsG_runs D DG DR hStart stC st hs ss a cC actsC)

/-! ## G3 (generic): ends -/

/-- **The ends after a host round** from lane `a`: per ending stretch its end gadget, `c ← μ·endF + c`. -/
def endsG (DG : DriverG τ) (z : C2) (actsC : List (Ride.Rider × C2)) :
    List Ride.Stretch → ℕ → C2 → StC τ → Cell → BM (C2 × StC τ)
  | [], _, cC, stC, _ => pure (cC, stC)
  | s :: ss, a, cC, stC, gate => DG.endG s.r (stC.pts s.r) stC.d a gate >>= fun ed ↦
      g2Mul (muOfC z actsC s.r) ed.1 cC >>= fun c' ↦
      endsG DG z actsC ss (layEnd (RideP.endItems s.r) a) c' { stC with d := ed.2 } gate

/-- **The statement each end gadget proves** (per rider, GADGETS.md G3 with the accumulator deferral): the circuit
invariant `DC` is kept; under `Ok`, for every represented driver state, the end program runs on the end's lanes. -/
def EndHyp (D : RideP.Driver σ) (DG : DriverG τ) (DR : Mem → τ → σ → Prop) (c : Ctx) (M : Mem) (Ok : Prop)
    (DC : Mem → τ → Prop) (gate : Cell) : Prop :=
  ∀ (r : Ride.Rider) (ptC : List C2) (dC : τ) (a : ℕ), DC M dC →
    HsA c M (DG.endG r ptC dC a gate) fun o ↦ DC M o.2 ∧ (Ok → ∀ d, DR M dC d →
      Runs M (layItems (RideP.endItems r) a) (D.endP r (ptC.map (ev2 M)) d)
        (fun res ↦ ev2 M o.1 = res.1 ∧ DR M o.2 res.2))

/-- **G3: the ends gadget re-executes `ends`.** -/
theorem endsG_runs (D : RideP.Driver σ) (DG : DriverG τ) (DR : Mem → τ → σ → Prop) {z : C2} {Ok : Prop}
    {DC : Mem → τ → Prop} {gate : Cell} (hz : ev2 M z = 0) (hEnd : EndHyp D DG DR c M Ok DC gate)
    (actsC : List (Ride.Rider × C2)) :
    ∀ (ss : List Ride.Stretch) (a : ℕ) (cC : C2) (stC : StC τ), DC M stC.d →
    HsA c M (endsG DG z actsC ss a cC stC gate) fun o ↦ DC M o.2.d ∧ (Ok → ∀ st, StRep DR M stC st →
      Runs M (layItems (ss.flatMap fun s ↦ RideP.endItems s.r) a)
        (RideP.ends D (actsV M actsC) ss (ev2 M cC) st)
        (fun res ↦ ev2 M o.1 = res.1 ∧ StRep DR M o.2 res.2))
  | [], _, _, _, hdc => hsA_pure ⟨hdc, fun _ _ hst ↦ runs_pure ⟨rfl, hst⟩⟩
  | s :: ss, a, cC, stC, hdc => by
    simp only [endsG]
    refine hsA_bind (hEnd s.r (stC.pts s.r) stC.d a hdc) fun ed hed ↦
      hsA_bind (hsA_of_hs (hs2_mul _ _ _)) fun c' hc' ↦
      hsA_mono (endsG_runs D DG DR hz hEnd actsC ss _ c' { stC with d := ed.2 } hed.1) fun o ho ↦
        ⟨ho.1, fun hok st hst ↦ ?_⟩
    rw [List.flatMap_cons, layItems_append]
    have hr := hed.2 hok st.d hst.1
    rw [hst.2.1 s.r] at hr
    simp only [RideP.ends]
    refine runs_bind hr fun res hres ↦ ?_
    have e : ev2 M cC + RideP.muOf (actsV M actsC) s.r * res.1 = ev2 M c' := by
      rw [hc', ev2_muOfC hz, hres.1]
      ring
    beta_reduce
    rw [e]
    exact ho.2 hok { st with d := res.2 } ⟨hres.2, hst.2.1, hst.2.2⟩

/-! ## G2: host rounds with riders -/

/-- The challenge cell of host round `h` is bound into every rider of the round (a copy: the same cell). -/
def bindPtC (P : List Ride.Stretch) (L h : ℕ) (x : C2) (stC : StC τ) : StC τ :=
  { stC with pts := fun r ↦
      if (Ride.ridersAt P L h).any (fun rk ↦ rk.1 == r) then stC.pts r ++ [x] else stC.pts r }

theorem stRep_bindPt {DR : Mem → τ → σ → Prop} (P : List Ride.Stretch) (L h : ℕ) (x : C2) {stC : StC τ}
    {st : RideP.St σ} (hst : StRep DR M stC st) :
    StRep DR M (bindPtC P L h x stC) (RideP.bindPt P L h (ev2 M x) st) := by
  refine ⟨hst.1, fun r ↦ ?_, hst.2.2⟩
  simp only [bindPtC, RideP.bindPt]
  split_ifs
  · simp [hst.2.1 r]
  · exact hst.2.1 r

/-- One host round of the program, its message and challenge grouped (`rideRounds_cons`). -/
def oneRound (D : RideP.Driver σ) (P : List Ride.Stretch) (L h : ℕ) (cv : E2) (acts : List (Ride.Rider × E2))
    (st : RideP.St σ) : VerifierProgram (E2 × E2 × List (Ride.Rider × E2) × RideP.St σ) :=
  RideP.joins D st (RideP.startsAt P L h) cv acts >>= fun ja ↦
  (roundPolyE2 4 ja.1 none >>= fun msg ↦ e2Sample gC3 >>= fun x ↦ pure (msg, x)) >>= fun mx ↦
  RideP.ends D ja.2 (RideP.endingAt P L h) (polyEvalF mx.1 mx.2) (RideP.bindPt P L h mx.2 st) >>= fun ec ↦
  pure (mx.2, ec.1, ja.2, ec.2)

theorem rideRounds_cons (D : RideP.Driver σ) (P : List Ride.Stretch) (L h : ℕ) (hs : List ℕ) (cv : E2)
    (acts : List (Ride.Rider × E2)) (st : RideP.St σ) :
    RideP.rideRounds D P L (h :: hs) cv acts st = oneRound D P L h cv acts st >>= fun r ↦
      RideP.rideRounds D P L hs r.2.1 r.2.2.1 r.2.2.2 >>= fun res ↦ pure (r.1 :: res.1, res.2) := by
  simp only [RideP.rideRounds, oneRound, bind_assoc, pure_bind]

theorem layEnd_G1 : ∀ (ss : List Ride.Stretch) (a : ℕ),
    layEnd (ss.map fun _ ↦ (.G 1 : Item)) a = a + 10 * ss.length
  | [], a => by simp [layEnd]
  | _ :: ss, a => by
    simp only [List.map_cons, layEnd, layEnd_G1 ss, List.length_cons]
    ring

/-- The lanes of a host round with its joins and ends. -/
theorem lay_round (P : List Ride.Stretch) (L h a : ℕ) :
    layItems (RideP.roundItemsR P L h) a =
      layItems ((RideP.startsAt P L h).map fun _ ↦ (.G 1 : Item)) a ++
      ([.e (a + 10 * (RideP.startsAt P L h).length), .e (a + 10 * (RideP.startsAt P L h).length + 2),
        .e (a + 10 * (RideP.startsAt P L h).length + 4), .k (a + 10 * (RideP.startsAt P L h).length + 6),
        .d (a + 10 * (RideP.startsAt P L h).length + 7) 2] ++
      layItems ((RideP.endingAt P L h).flatMap fun s ↦ RideP.endItems s.r)
        (a + 10 * (RideP.startsAt P L h).length + 16)) := by
  rw [RideP.roundItemsR, layItems_append, layEnd_G1, lay_rnd3]

/-- **One host round with riders** from lane `a`. -/
def roundG (DG : DriverG τ) (z : C2) (P : List Ride.Stretch) (L h a : ℕ) (cC : C2)
    (actsC : List (Ride.Rider × C2)) (stC : StC τ) (gate : Cell) :
    BM (C2 × C2 × List (Ride.Rider × C2) × StC τ) :=
  joinsG DG z stC (RideP.startsAt P L h) a cC actsC >>= fun ja ↦
  sc4Round (a + 10 * (RideP.startsAt P L h).length) ja.1 >>= fun rc ↦
  endsG DG z ja.2 (RideP.endingAt P L h) (a + 10 * (RideP.startsAt P L h).length + 16) rc.2
    (bindPtC P L h rc.1 stC) gate >>= fun ec ↦
  pure (rc.1, ec.1, ja.2, ec.2)

section Rounds

variable (D : RideP.Driver σ) (DG : DriverG τ) (DR : Mem → τ → σ → Prop) {z : C2} {Ok : Prop}
  {DC : Mem → τ → Prop} {gate : Cell}

/-- **G2, one round: the round gadget re-executes one host round** (joins, the host's message and challenge, the
binding, the ends). -/
theorem roundG_runs (hz : ev2 M z = 0) (hStart : StartHyp D DG DR c M z) (hEnd : EndHyp D DG DR c M Ok DC gate)
    (P : List Ride.Stretch) (L h a : ℕ) (cC : C2) (actsC : List (Ride.Rider × C2)) (stC : StC τ)
    (hdc : DC M stC.d) :
    HsA c M (roundG DG z P L h a cC actsC stC gate) fun o ↦ DC M o.2.2.2.d ∧ (Ok → ∀ st, StRep DR M stC st →
      Runs M (layItems (RideP.roundItemsR P L h) a) (oneRound D P L h (ev2 M cC) (actsV M actsC) st)
        (fun res ↦ res.1 = ev2 M o.1 ∧ ev2 M o.2.1 = res.2.1 ∧ actsV M o.2.2.1 = res.2.2.1 ∧
          StRep DR M o.2.2.2 res.2.2.2)) := by
  unfold roundG
  refine hsA_bind (hsA_of_hs (hs_forall fun st hst ↦
    joinsG_runs D DG DR hStart stC st hst (RideP.startsAt P L h) a cC actsC)) fun ja hja ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_sc4Round _ _)) fun rc hrc ↦ ?_
  refine hsA_bind (endsG_runs D DG DR hz hEnd ja.2 _ _ rc.2 (bindPtC P L h rc.1 stC) hdc) fun ec hec ↦
    hsA_pure ⟨hec.1, fun hok st hst ↦ ?_⟩
  rw [lay_round]
  unfold oneRound
  refine runs_bind (hja st hst) fun jr hjr ↦ ?_
  beta_reduce
  refine runs_bind (runs_plain4 gC3 (by norm_num) _ jr.1) fun mx hmx ↦ ?_
  have hv : polyEvalF mx.1 mx.2 = ev2 M rc.2 := by
    rw [hmx, hrc.2, ← hjr.1]
    simp only [polyEvalF, List.foldr]
    ring
  have hx : mx.2 = ev2 M rc.1 := by rw [hmx, hrc.1]
  beta_reduce
  rw [hv, hx, ← hjr.2]
  refine runs_bind' (l₂ := []) (List.append_nil _).symm
    (hec.2 hok _ (stRep_bindPt P L h rc.1 hst)) fun ecr hecr ↦ runs_pure ⟨rfl, hecr.1, rfl, hecr.2⟩

/-- **The host layer's position rounds with riders** from lane `a`. -/
def roundsG (DG : DriverG τ) (z : C2) (P : List Ride.Stretch) (L : ℕ) :
    List ℕ → ℕ → C2 → List (Ride.Rider × C2) → StC τ → Cell →
      BM (List C2 × C2 × List (Ride.Rider × C2) × StC τ)
  | [], _, cC, actsC, stC, _ => pure ([], cC, actsC, stC)
  | h :: hs, a, cC, actsC, stC, gate => roundG DG z P L h a cC actsC stC gate >>= fun r ↦
      roundsG DG z P L hs (layEnd (RideP.roundItemsR P L h) a) r.2.1 r.2.2.1 r.2.2.2 gate >>= fun res ↦
      pure (r.1 :: res.1, res.2)

/-- **G2: the rounds gadget re-executes `rideRounds`.** -/
theorem roundsG_runs (hz : ev2 M z = 0) (hStart : StartHyp D DG DR c M z) (hEnd : EndHyp D DG DR c M Ok DC gate)
    (P : List Ride.Stretch) (L : ℕ) :
    ∀ (hs : List ℕ) (a : ℕ) (cC : C2) (actsC : List (Ride.Rider × C2)) (stC : StC τ), DC M stC.d →
    HsA c M (roundsG DG z P L hs a cC actsC stC gate) fun o ↦ DC M o.2.2.2.d ∧ (Ok → ∀ st, StRep DR M stC st →
      Runs M (layItems (hs.flatMap (RideP.roundItemsR P L)) a)
        (RideP.rideRounds D P L hs (ev2 M cC) (actsV M actsC) st)
        (fun res ↦ res.1 = o.1.map (ev2 M) ∧ ev2 M o.2.1 = res.2.1 ∧ actsV M o.2.2.1 = res.2.2.1 ∧
          StRep DR M o.2.2.2 res.2.2.2))
  | [], _, _, _, _, hdc => hsA_pure ⟨hdc, fun _ _ hst ↦ runs_pure ⟨rfl, rfl, rfl, hst⟩⟩
  | h :: hs, a, cC, actsC, stC, hdc => by
    simp only [roundsG]
    refine hsA_bind (roundG_runs D DG DR hz hStart hEnd P L h a cC actsC stC hdc) fun r hr ↦
      hsA_bind (roundsG_runs hz hStart hEnd P L hs _ r.2.1 r.2.2.1 r.2.2.2 hr.1) fun res hres ↦
        hsA_pure ⟨hres.1, fun hok st hst ↦ ?_⟩
    rw [List.flatMap_cons, layItems_append, rideRounds_cons]
    refine runs_bind (hr.2 hok st hst) fun x hx ↦ ?_
    beta_reduce
    rw [← hx.2.1, ← hx.2.2.1]
    refine runs_bind' (l₂ := []) (List.append_nil _).symm (hres.2 hok _ hx.2.2.2) fun y hy ↦
      runs_pure ⟨?_, hy.2.1, hy.2.2.1, hy.2.2.2⟩
    show x.1 :: y.1 = (r.1 :: res.1).map (ev2 M)
    rw [hx.1, hy.1]
    rfl

end Rounds

end Lvm6.QR
