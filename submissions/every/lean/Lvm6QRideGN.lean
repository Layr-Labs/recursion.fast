-- New for M-f4b (fold F4, step 2): host rounds with riders whose host message has a count given by the schedule.
import Lvm6QRideG

/-!
# Host rounds of two degrees with riders (count-generic `roundG`)

An H(0) host layer has host rounds of two degrees (`directions/M-f4/INTERFACE.md` §4, F1's `cntR`): a `z` round, or
a slot round carrying a cubic rider, reads 4 coefficients (`c₀ c₂ c₃`, 16 lanes); a plain quadratic slot round reads
3 (`c₀ c₂`, 14 lanes). This module makes the round gadget take the count `n`:

* **`roundItemsN P L h n`**: the round's items with `rnd (n − 1) 2` (F1's `roundItemsRK kd P L h` is this at
  `n = cntR kd P L h`; at `n = 4` it is today's `RideP.roundItemsR`, `roundItemsN_four`).
* **`oneRoundN`**: the program's round (`RideP.joins`, `roundPolyE2 n`, `e2Sample gC3`, the binding, `RideP.ends`):
  the body of F1's `rideRoundsN … cnt` at `cnt h = n`.
* **`hostRoundG n q`**: `sc4Round` for `n = 4`, else `scRound2` (count 3).
* **`roundGN`**, **`roundGN_runs`**: joins, the host round of count `n`, the challenge bound into the round's riders,
  the ends; re-executes `oneRoundN` for `n = 3` or `n = 4`. At `n = 4` the gadget is today's `roundG`
  (`roundGN_four`, `rfl`).
* **`roundsGN`**, **`roundsGN_runs`**: the rounds over a list of host rounds with a count per round
  (`cnt : ℕ → ℕ`), re-executing `rideRoundsNP` (F1's `rideRoundsN`, restated here on today's names).
-/

set_option autoImplicit false

namespace Lvm6.QR

open LeanVM.Parameters (E2)
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.K Lvm6.KPack Lvm6.QK
open Lvm6 (Item rep rnd)

variable {σ τ : Type} {c : Ctx} {M : Mem}

/-- The items of host round `h` reading `n` coefficients, with its joins and ends. -/
def roundItemsN (P : List Ride.Stretch) (L h n : ℕ) : List Item :=
  (RideP.startsAt P L h).map (fun _ ↦ (.G 1 : Item)) ++
    (rnd (n - 1) 2 ++ (RideP.endingAt P L h).flatMap (fun s ↦ RideP.endItems s.r))

theorem roundItemsN_four (P : List Ride.Stretch) (L h : ℕ) : roundItemsN P L h 4 = RideP.roundItemsR P L h := rfl

/-- The lanes a host round of count `n` occupies (`c₀ … ` then the ground group). -/
def hostLanes (n : ℕ) : ℕ := 2 * (n - 1) + 10

/-- One host round of the program with count `n`, its message and challenge grouped. -/
def oneRoundN (D : RideP.Driver σ) (P : List Ride.Stretch) (L h n : ℕ) (cv : E2) (acts : List (Ride.Rider × E2))
    (st : RideP.St σ) : VerifierProgram (E2 × E2 × List (Ride.Rider × E2) × RideP.St σ) :=
  RideP.joins D st (RideP.startsAt P L h) cv acts >>= fun ja ↦
  (roundPolyE2 n ja.1 none >>= fun msg ↦ e2Sample gC3 >>= fun x ↦ pure (msg, x)) >>= fun mx ↦
  RideP.ends D ja.2 (RideP.endingAt P L h) (polyEvalF mx.1 mx.2) (RideP.bindPt P L h mx.2 st) >>= fun ec ↦
  pure (mx.2, ec.1, ja.2, ec.2)

theorem oneRoundN_four (D : RideP.Driver σ) (P : List Ride.Stretch) (L h : ℕ) :
    oneRoundN D P L h 4 = oneRound D P L h := rfl

/-- **The program's rounds with a count per round** (F1's `RideP.rideRoundsN`, on today's names). -/
def rideRoundsNP (D : RideP.Driver σ) (P : List Ride.Stretch) (L : ℕ) (cnt : ℕ → ℕ) :
    List ℕ → E2 → List (Ride.Rider × E2) → RideP.St σ →
      VerifierProgram (List E2 × E2 × List (Ride.Rider × E2) × RideP.St σ)
  | [], cv, acts, st => pure ([], cv, acts, st)
  | h :: hs, cv, acts, st =>
    RideP.joins D st (RideP.startsAt P L h) cv acts >>= fun ja =>
    roundPolyE2 (cnt h) ja.1 none >>= fun msg => e2Sample gC3 >>= fun x =>
    RideP.ends D ja.2 (RideP.endingAt P L h) (polyEvalF msg x) (RideP.bindPt P L h x st) >>= fun ec =>
    rideRoundsNP D P L cnt hs ec.1 ja.2 ec.2 >>= fun res => pure (x :: res.1, res.2)

theorem rideRoundsNP_cons (D : RideP.Driver σ) (P : List Ride.Stretch) (L : ℕ) (cnt : ℕ → ℕ) (h : ℕ)
    (hs : List ℕ) (cv : E2) (acts : List (Ride.Rider × E2)) (st : RideP.St σ) :
    rideRoundsNP D P L cnt (h :: hs) cv acts st = oneRoundN D P L h (cnt h) cv acts st >>= fun r ↦
      rideRoundsNP D P L cnt hs r.2.1 r.2.2.1 r.2.2.2 >>= fun res ↦ pure (r.1 :: res.1, res.2) := by
  simp only [rideRoundsNP, oneRoundN, bind_assoc, pure_bind]

theorem rideRoundsNP_four (D : RideP.Driver σ) (P : List Ride.Stretch) (L : ℕ) : ∀ (hs : List ℕ) (cv : E2)
    (acts : List (Ride.Rider × E2)) (st : RideP.St σ),
    rideRoundsNP D P L (fun _ ↦ 4) hs cv acts st = RideP.rideRounds D P L hs cv acts st
  | [], _, _, _ => rfl
  | h :: hs, cv, acts, st => by
    rw [rideRoundsNP_cons, rideRounds_cons]
    simp only [oneRoundN_four, rideRoundsNP_four D P L hs]

/-- The lanes of a host round of count `n ∈ {3, 4}` with its joins and ends. -/
theorem lay_roundN (P : List Ride.Stretch) (L h a n : ℕ) (hn : n = 3 ∨ n = 4) :
    layItems (roundItemsN P L h n) a =
      layItems ((RideP.startsAt P L h).map fun _ ↦ (.G 1 : Item)) a ++
      (layItems (rnd (n - 1) 2) (a + 10 * (RideP.startsAt P L h).length) ++
      layItems ((RideP.endingAt P L h).flatMap fun s ↦ RideP.endItems s.r)
        (a + 10 * (RideP.startsAt P L h).length + hostLanes n)) := by
  rw [roundItemsN, layItems_append, layEnd_G1, layItems_append]
  congr 3
  all_goals (rcases hn with rfl | rfl <;> simp [rnd, layEnd, hostLanes])

/-- The host's message and challenge of a round of count `n` (`4`: `sc4Round`; otherwise count 3: `scRound2`). -/
def hostRoundG (n q : ℕ) (cC : C2) : BM (C2 × C2) :=
  if n = 4 then sc4Round q cC else scRound2 q cC

/-- `hostRoundG` re-executes the program's host round of count `n ∈ {3, 4}`: the message read and the challenge
drawn, and the next claim `polyEvalF msg x`. -/
theorem hostRoundG_runs (n q : ℕ) (hn : n = 3 ∨ n = 4) (cC : C2) :
    Hs c M (hostRoundG n q cC) fun rc ↦
      Runs M (layItems (rnd (n - 1) 2) q)
        (roundPolyE2 n (ev2 M cC) none >>= fun msg ↦ e2Sample gC3 >>= fun x ↦ pure (msg, x))
        (fun mx ↦ mx.2 = ev2 M rc.1 ∧ polyEvalF mx.1 mx.2 = ev2 M rc.2) := by
  rcases hn with rfl | rfl
  · refine hs_mono (hs_scRound2 q cC) fun rc ⟨h1, h2⟩ ↦ ?_
    have e : layItems (rnd (3 - 1) 2) q = [.e q, .e (q + 2), .k (q + 4), .d (q + 5) 2] := by
      simp [rnd, layItems, List.range_succ]
    rw [e]
    refine runs_mono (runs_plain3 gC3 (by norm_num) q _) fun mx hmx ↦ ⟨by rw [hmx, h1], ?_⟩
    rw [hmx]
    simp only [ev2, h2, h1, polyEvalF, List.foldr, scStep2, FE2.toE2_add, FE2.fe2_mul_eq]
    ring
  · refine hs_mono (hs_sc4Round q cC) fun rc hrc ↦ ?_
    have e : layItems (rnd (4 - 1) 2) q = [.e q, .e (q + 2), .e (q + 4), .k (q + 6), .d (q + 7) 2] := by
      simp [rnd, layItems, List.range_succ]
    rw [e]
    refine runs_mono (runs_plain4 gC3 (by norm_num) q _) fun mx hmx ↦ ⟨by rw [hmx, hrc.1], ?_⟩
    rw [hmx, hrc.2]
    simp only [polyEvalF, List.foldr]
    ring

/-- **One host round of count `n` with riders** from lane `a`. -/
def roundGN (DG : DriverG τ) (z : C2) (P : List Ride.Stretch) (L h n a : ℕ) (cC : C2)
    (actsC : List (Ride.Rider × C2)) (stC : StC τ) (gate : Cell) :
    BM (C2 × C2 × List (Ride.Rider × C2) × StC τ) :=
  joinsG DG z stC (RideP.startsAt P L h) a cC actsC >>= fun ja ↦
  hostRoundG n (a + 10 * (RideP.startsAt P L h).length) ja.1 >>= fun rc ↦
  endsG DG z ja.2 (RideP.endingAt P L h) (a + 10 * (RideP.startsAt P L h).length + hostLanes n) rc.2
    (bindPtC P L h rc.1 stC) gate >>= fun ec ↦
  pure (rc.1, ec.1, ja.2, ec.2)

theorem roundGN_four (DG : DriverG τ) (z : C2) (P : List Ride.Stretch) (L h : ℕ) :
    roundGN DG z P L h 4 = roundG DG z P L h := rfl

section Rounds

variable (D : RideP.Driver σ) (DG : DriverG τ) (DR : Mem → τ → σ → Prop) {z : C2} {Ok : Prop}
  {DC : Mem → τ → Prop} {gate : Cell}

/-- **One host round of count `n ∈ {3, 4}`: the round gadget re-executes `oneRoundN`** (joins, the host's message
and challenge, the binding, the ends). -/
theorem roundGN_runs (hz : ev2 M z = 0) (hStart : StartHyp D DG DR c M z)
    (hEnd : EndHyp D DG DR c M Ok DC gate) (P : List Ride.Stretch) (L h n a : ℕ) (hn : n = 3 ∨ n = 4) (cC : C2)
    (actsC : List (Ride.Rider × C2)) (stC : StC τ) (hdc : DC M stC.d) :
    HsA c M (roundGN DG z P L h n a cC actsC stC gate) fun o ↦ DC M o.2.2.2.d ∧ (Ok → ∀ st, StRep DR M stC st →
      Runs M (layItems (roundItemsN P L h n) a) (oneRoundN D P L h n (ev2 M cC) (actsV M actsC) st)
        (fun res ↦ res.1 = ev2 M o.1 ∧ ev2 M o.2.1 = res.2.1 ∧ actsV M o.2.2.1 = res.2.2.1 ∧
          StRep DR M o.2.2.2 res.2.2.2)) := by
  unfold roundGN
  refine hsA_bind (hsA_of_hs (hs_forall fun st hst ↦
    joinsG_runs D DG DR hStart stC st hst (RideP.startsAt P L h) a cC actsC)) fun ja hja ↦ ?_
  refine hsA_bind (hsA_of_hs (hostRoundG_runs n _ hn ja.1)) fun rc hrc ↦ ?_
  refine hsA_bind (endsG_runs D DG DR hz hEnd ja.2 _ _ rc.2 (bindPtC P L h rc.1 stC) hdc) fun ec hec ↦
    hsA_pure ⟨hec.1, fun hok st hst ↦ ?_⟩
  rw [lay_roundN P L h a n hn]
  unfold oneRoundN
  refine runs_bind (hja st hst) fun jr hjr ↦ ?_
  beta_reduce
  rw [← hjr.1]
  refine runs_bind hrc fun mx hmx ↦ ?_
  beta_reduce
  rw [hmx.2, hmx.1, ← hjr.2]
  refine runs_bind' (l₂ := []) (List.append_nil _).symm
    (hec.2 hok _ (stRep_bindPt P L h rc.1 hst)) fun ecr hecr ↦ runs_pure ⟨rfl, hecr.1, rfl, hecr.2⟩

/-- **The host layer's rounds with riders, a count per round** (`cnt h`) from lane `a`. -/
def roundsGN (DG : DriverG τ) (z : C2) (P : List Ride.Stretch) (L : ℕ) (cnt : ℕ → ℕ) :
    List ℕ → ℕ → C2 → List (Ride.Rider × C2) → StC τ → Cell →
      BM (List C2 × C2 × List (Ride.Rider × C2) × StC τ)
  | [], _, cC, actsC, stC, _ => pure ([], cC, actsC, stC)
  | h :: hs, a, cC, actsC, stC, gate => roundGN DG z P L h (cnt h) a cC actsC stC gate >>= fun r ↦
      roundsGN DG z P L cnt hs (layEnd (roundItemsN P L h (cnt h)) a) r.2.1 r.2.2.1 r.2.2.2 gate >>= fun res ↦
      pure (r.1 :: res.1, res.2)

theorem roundsGN_four (DG : DriverG τ) (z : C2) (P : List Ride.Stretch) (L : ℕ) : ∀ (hs : List ℕ) (a : ℕ)
    (cC : C2) (actsC : List (Ride.Rider × C2)) (stC : StC τ) (gate : Cell),
    roundsGN DG z P L (fun _ ↦ 4) hs a cC actsC stC gate = roundsG DG z P L hs a cC actsC stC gate
  | [], _, _, _, _, _ => rfl
  | h :: hs, a, cC, actsC, stC, gate => by
    simp only [roundsGN, roundsG, roundGN_four, roundItemsN_four, roundsGN_four DG z P L hs]

/-- **The rounds gadget re-executes `rideRoundsNP`** when every round's count is 3 or 4. -/
theorem roundsGN_runs (hz : ev2 M z = 0) (hStart : StartHyp D DG DR c M z)
    (hEnd : EndHyp D DG DR c M Ok DC gate) (P : List Ride.Stretch) (L : ℕ) (cnt : ℕ → ℕ) :
    ∀ (hs : List ℕ), (∀ h ∈ hs, cnt h = 3 ∨ cnt h = 4) →
    ∀ (a : ℕ) (cC : C2) (actsC : List (Ride.Rider × C2)) (stC : StC τ), DC M stC.d →
    HsA c M (roundsGN DG z P L cnt hs a cC actsC stC gate) fun o ↦ DC M o.2.2.2.d ∧
      (Ok → ∀ st, StRep DR M stC st →
        Runs M (layItems (hs.flatMap fun h ↦ roundItemsN P L h (cnt h)) a)
          (rideRoundsNP D P L cnt hs (ev2 M cC) (actsV M actsC) st)
          (fun res ↦ res.1 = o.1.map (ev2 M) ∧ ev2 M o.2.1 = res.2.1 ∧ actsV M o.2.2.1 = res.2.2.1 ∧
            StRep DR M o.2.2.2 res.2.2.2))
  | [], _, _, _, _, _, hdc => hsA_pure ⟨hdc, fun _ _ hst ↦ runs_pure ⟨rfl, rfl, rfl, hst⟩⟩
  | h :: hs, hc, a, cC, actsC, stC, hdc => by
    simp only [roundsGN]
    refine hsA_bind (roundGN_runs D DG DR hz hStart hEnd P L h (cnt h) a (hc h (by simp)) cC actsC stC hdc)
      fun r hr ↦ hsA_bind (roundsGN_runs hz hStart hEnd P L cnt hs (fun h' hh ↦ hc h' (by simp [hh])) _
        r.2.1 r.2.2.1 r.2.2.2 hr.1) fun res hres ↦ hsA_pure ⟨hres.1, fun hok st hst ↦ ?_⟩
    rw [List.flatMap_cons, layItems_append, rideRoundsNP_cons]
    refine runs_bind (hr.2 hok st hst) fun x hx ↦ ?_
    beta_reduce
    rw [← hx.2.1, ← hx.2.2.1]
    refine runs_bind' (l₂ := []) (List.append_nil _).symm (hres.2 hok _ hx.2.2.2) fun y hy ↦
      runs_pure ⟨?_, hy.2.1, hy.2.2.1, hy.2.2.2⟩
    show x.1 :: y.1 = (r.1 :: res.1).map (ev2 M)
    rw [hx.1, hy.1]
    rfl

end Rounds

/-! ## Held claims weighted by the rounds they were paused through

A rider that stops before the last host rounds of its layer is paused through them: its share of the running claim is
carried through each paused round multiplied by that round's challenge (the round's message omits the derived
coefficient). At the pivot (or a close) the held claim is removed with that weight: `c + Σ μ_j·b_j·Π x_h`. The weight
is a product of challenge cells the gadget already has; with no pause (`[]`) no extra row is written. -/

/-- `acc·Π xs` (one row per factor). -/
def prodG (z : C2) : C2 → List C2 → BM C2
  | acc, [] => pure acc
  | acc, x :: xs => g2Mul acc x z >>= fun a ↦ prodG z a xs

theorem hs_prodG {z : C2} (hz : ev2 M z = 0) : ∀ (acc : C2) (xs : List C2),
    Hs c M (prodG z acc xs) fun o ↦ ev2 M o = ev2 M acc * (xs.map (ev2 M)).prod
  | acc, [] => hs_pure (by simp)
  | acc, x :: xs => by
    simp only [prodG]
    refine hs_bind (hs2_mul _ _ _) fun a ha ↦ hs_mono (hs_prodG hz a xs) fun o ho ↦ ?_
    rw [ho, ha, hz]
    simp only [List.map_cons, List.prod_cons]
    ring

/-- **`acc + Σ μ_j·(b_j·Π_h x_h)`** over the held riders `(μ_j, b_j, [x_h of its paused rounds])`. -/
def bsumWG (z : C2) : List (C2 × C2 × List C2) → C2 → BM C2
  | [], acc => pure acc
  | t :: ts, acc => prodG z t.2.1 t.2.2 >>= fun bw ↦ g2Mul t.1 bw acc >>= fun a ↦ bsumWG z ts a

theorem hs_bsumWG {z : C2} (hz : ev2 M z = 0) : ∀ (ts : List (C2 × C2 × List C2)) (acc : C2),
    Hs c M (bsumWG z ts acc) fun o ↦ ev2 M o = ev2 M acc +
      (ts.map fun t ↦ ev2 M t.1 * (ev2 M t.2.1 * (t.2.2.map (ev2 M)).prod)).sum
  | [], acc => hs_pure (by simp)
  | t :: ts, acc => by
    simp only [bsumWG]
    refine hs_bind (hs_prodG hz _ _) fun bw hbw ↦ hs_bind (hs2_mul _ _ _) fun a ha ↦
      hs_mono (hs_bsumWG hz ts a) fun o ho ↦ ?_
    rw [ho, ha, hbw]
    simp only [List.map_cons, List.sum_cons]
    ring

end Lvm6.QR
