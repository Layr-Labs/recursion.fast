-- New for M-f4c (fold F4, step 2): the host layer of the H(0) kind with riders, held claims weighted at the pivot.
import Lvm6QRideGN
import Lvm6QRideL
import Lvm6QKLayH
import Lvm6RideDrvK

/-!
# The H(0) host layer with riders (`layBodyRH`, `layerRGH`)

An `H` host layer (F1's `Lvm6.K.RideP.layerRH`): today's head, nine host rounds with riders (`z` rounds h0–5 with
count 4; slot rounds h6–8 with count 3, or 4 when a cubic rider rides them: `RideP.cntR`), then the pivot: `m₀ m₁`,
the held claims `b_j` of the riders in flight, `β`.

**The pause weight** (main's decision (a), 2026-12-18; F1's `RideP.heldFac` / `RideP.bsumP`): a round's message
omits `c₁`, which the verifier derives from its running claim. A rider that stops before h8 leaves its share `μ·b`
in the running claim, and each later round multiplies it by that round's challenge. At the pivot the host's value is
therefore `v = c + Σ_j μ_j · b_j · Π_{h = h₀+n … 8} x_h` (`bsumPG`, an empty product for a rider that rode to h8).

* `pauseC`, `bsumPG` (with `prodG` of `Lvm6QRideGN`), `hs_bsumPG`: the weighted sum in the circuit (`muOfC · Π x_h` then `· b + acc`).
* `pivotRW`, `layerRHW`: the program with the weight (F1's announced form of `pivotR` / `layerRH`, which F1's
  `pivotR` does not use yet). `rideRoundsN_eq`: F1's `rideRoundsN` is `rideRoundsNP`.
* **`layBodyRH`**, **`layBodyRH_runs`**: the body re-executes `layerRHW` on the items `RideP.hostItemsRH`
  (head checks asserted, the pivot's next claim represented by `WRep.ot (rz, B)`, the held claims updated, no
  binding at `β`).
* `layWRH`, **`layerRGH`**, **`layerRGH_runs`**: the layer on an incoming claim carried as `lt` (after a `K` layer)
  or `ot` (after an `H` layer).
-/

set_option autoImplicit false

namespace Lvm6.QR

open LeanVM.Parameters (E2)
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr (Shape)
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.K Lvm6.KPack Lvm6.QK
open Lvm.Q1 (iotaPos eqAtG prodWG)
open Lvm6 (Item rep rnd)

variable {σ τ : Type} {c : Ctx} {M : Mem}

/-! ## The program with the pause weight -/

/-- **The pivot of an `H` layer with riders in flight**, the held claims weighted by the rounds they were paused
through (F1's `pivotR` with `bsumP … 9 lv.1`). -/
def pivotRW (P : List Ride.Stretch) (L : ℕ) (acts : List (Ride.Rider × E2)) (st : RideP.St σ) (claim : KClaim E2)
    (s : E2) (point : List E2) (lv : List E2 × E2) : VerifierProgram (KClaim E2 × RideP.St σ) :=
  e2Reads 2 >>= fun m =>
  e2Reads (RideP.inflightAt P L).length >>= fun bs =>
  e2Sample gC2 >>= fun beta =>
  pure (Lvm6.KH.pivotClaim claim.weights s point (lv.1.take 6) (lv.1.drop 6)
      (lv.2 + RideP.bsumP P L acts 9 lv.1 bs) (m.getD 0 0) (m.getD 1 0) beta,
    { st with held := RideP.heldOf P L bs st.held })

/-- **An `H` layer with riders** (F1's `layerRH` with `pivotRW`). -/
def layerRHW (D : RideP.Driver σ) (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) (κ L : ℕ) (claim : KClaim E2)
    (st : RideP.St σ) : VerifierProgram (KClaim E2 × RideP.St σ) :=
  e2Reads LeanVM.Protocol.Verifier.productBits >>= fun product ↦
  VerifierProgram.require (projectedF claim product + iotaSF Shape.tape κ L claim *
    sumF claim.mu = claim.value) >>= fun _ ↦
  e2Sample gC46 >>= fun s ↦
  packRoundsN gC3 claim.point (polyEvalF product s) >>= fun vp ↦
  RideP.rideRoundsN D P L (RideP.cntR kd P L) (List.range 9) vp.1 [] st >>= fun rr =>
  pivotRW P L rr.2.2.1 rr.2.2.2 claim s vp.2 (rr.1, rr.2.1)

/-- F1's `rideRoundsN` is `rideRoundsNP` (same body). -/
theorem rideRoundsN_eq (D : RideP.Driver σ) (P : List Ride.Stretch) (L : ℕ) (cnt : ℕ → ℕ) :
    ∀ (hs : List ℕ) (cv : E2) (acts : List (Ride.Rider × E2)) (st : RideP.St σ),
    RideP.rideRoundsN D P L cnt hs cv acts st = rideRoundsNP D P L cnt hs cv acts st
  | [], _, _, _ => rfl
  | h :: hs, cv, acts, st => by
    simp only [RideP.rideRoundsN, rideRoundsNP, rideRoundsN_eq D P L cnt hs]

/-- F1's round items are `roundItemsN` at the schedule's count. -/
theorem roundItemsRK_eq (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) (L h : ℕ) :
    RideP.roundItemsRK kd P L h = roundItemsN P L h (RideP.cntR kd P L h) := rfl

/-! ## The weighted sum of the held claims -/

/-- The challenges of the rounds a stretch is paused through (after its last round, to the layer's `nh`-th). -/
def pauseC (z : C2) (nh : ℕ) (s : Ride.Stretch) (xs : List C2) : List C2 :=
  (List.range' (s.h₀ + s.n) (nh - (s.h₀ + s.n))).map fun h ↦ xs.getD h z

theorem ev2_pauseC {z : C2} (hz : ev2 M z = 0) (nh : ℕ) (s : Ride.Stretch) (xs : List C2) :
    ((pauseC z nh s xs).map (ev2 M)).prod = RideP.heldFac nh s (xs.map (ev2 M)) := by
  simp only [pauseC, RideP.heldFac, List.map_map]
  congr 1
  refine List.map_congr_left fun h _ ↦ ?_
  show ev2 M (xs.getD h z) = _
  exact Lvm6.QK.ev2_getDz rfl hz h

/-- `acc ← μ_j · Π x_h · b_j + acc` over the riders in flight (`RideP.bsumP`). -/
def bsumPG (z : C2) (actsC : List (Ride.Rider × C2)) (nh : ℕ) (xs : List C2) :
    List Ride.Stretch → List C2 → C2 → BM C2
  | [], _, acc => pure acc
  | _ :: _, [], acc => pure acc
  | s :: fl, b :: bs, acc =>
    prodG z (muOfC z actsC s.r) (pauseC z nh s xs) >>= fun m ↦ g2Mul m b acc >>= fun a' ↦
      bsumPG z actsC nh xs fl bs a'

theorem hs_bsumPG {z : C2} (hz : ev2 M z = 0) (actsC : List (Ride.Rider × C2)) (nh : ℕ) (xs : List C2) :
    ∀ (fl : List Ride.Stretch) (bsC : List C2) (acc : C2), Hs c M (bsumPG z actsC nh xs fl bsC acc) fun o ↦
      ev2 M o = ev2 M acc + (List.zipWith (fun (sx : Ride.Stretch) b ↦
        RideP.muOf (actsV M actsC) sx.r * RideP.heldFac nh sx (xs.map (ev2 M)) * b) fl (bsC.map (ev2 M))).sum
  | [], _, acc => hs_pure (by simp)
  | _ :: _, [], acc => hs_pure (by simp)
  | s :: fl, b :: bs, acc => by
    simp only [bsumPG]
    refine hs_bind (hs_prodG hz _ _) fun m hm ↦ hs_bind (hs2_mul _ _ _) fun a' ha' ↦
      hs_mono (hs_bsumPG hz actsC nh xs fl bs a') fun o ho ↦ ?_
    rw [ho, ha', hm, ev2_muOfC hz, ev2_pauseC hz]
    simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons]
    ring

/-! ## The rounds -/

theorem hsA_roundsGN_len (DG : DriverG τ) (z : C2) (P : List Ride.Stretch) (L : ℕ) (cnt : ℕ → ℕ) (gate : Cell) :
    ∀ (hs : List ℕ) (a : ℕ) (cC : C2) (actsC : List (Ride.Rider × C2)) (stC : StC τ),
    HsA c M (roundsGN DG z P L cnt hs a cC actsC stC gate) fun o ↦ o.1.length = hs.length
  | [], _, _, _, _ => hsA_pure rfl
  | h :: hs, a, cC, actsC, stC => by
    simp only [roundsGN]
    exact hsA_bind (hsA_true _) fun r _ ↦ hsA_bind (hsA_roundsGN_len DG z P L cnt gate hs _ _ _ _) fun res hres ↦
      hsA_pure (by simp [hres])

/-- The items of an `H` host layer's nine host rounds. -/
abbrev roundsItemsH (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) (L : ℕ) : List Item :=
  (List.range 9).flatMap fun h ↦ roundItemsN P L h (RideP.cntR kd P L h)

theorem hostItemsRH_eq (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) (κ L : ℕ) : RideP.hostItemsRH kd P κ L =
    [.E 47] ++ ([.G 6] ++ (rep (κ - 4) (rnd 2 2) ++
      (roundsItemsH kd P L ++ ([.E (2 + (RideP.inflightAt P L).length)] ++ [.G 2])))) := rfl

/-- The first lane of the pivot (`m₀`). -/
abbrev lRH (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) (κ L q : ℕ) : ℕ := layEnd (roundsItemsH kd P L) (lC κ q)

/-! ## The layer's body -/

/-- **The H(0) host layer with riders on a claim** whose iota weights are `fs` and whose lane weights at a `z`
point are `lnG`. -/
def layBodyRH (DG : DriverG τ) (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) (κ L q : ℕ) (claim : ClaimC)
    (gate : Cell) (z one : C2) (fs : List C2) (lnG : List C2 → BM (List C2)) (stC : StC τ) :
    BM (ClaimC × StC τ) :=
  let prodC := (List.range 47).map fun k ↦ ld2 (q + 2 * k)
  let s := ld2 (lA q + 1)
  let r := lRH kd P κ L q
  let m := (RideP.inflightAt P L).length
  let m0 := ld2 r
  let m1 := ld2 (r + 2)
  let bsC := (List.range m).map fun j ↦ ld2 (r + 2 * 2 + 2 * j)
  let β := ld2 (layEnd [.E (2 + m)] r + 1)
  projG z claim.mu prodC >>= fun proj ↦
  iotaT z L fs >>= fun iota ↦
  g2Sum z claim.mu >>= fun sm ↦ g2Mul iota sm proj >>= fun e1 ↦ g2Add e1 claim.value >>= fun e1' ↦
  g2Assert e1' gate >>= fun _ ↦
  instG z one s >>= fun mu' ↦ g2Sum z mu' >>= fun kap ↦
  hornerG z s prodC >>= fun v0 ↦
  eqRounds6 (lB q) v0 claim.point >>= fun vp ↦
  roundsGN DG z P L (RideP.cntR kd P L) (List.range 9) (lC κ q) vp.1 [] stC gate >>= fun rr ↦
  lnG (rr.1.take 6) >>= fun W ↦
  bsumPG z rr.2.2.1 9 rr.1 (RideP.inflightAt P L) bsC rr.2.1 >>= fun v ↦
  pivotG z one kap m0 m1 β v W (rr.1.drop 6) >>= fun pv ↦
  pure (⟨pv.2, mu', vp.2, .ot (rr.1.take 6) pv.1⟩,
    { rr.2.2.2 with held := heldUpd (RideP.inflightAt P L) bsC rr.2.2.2.held })

section Body

variable (D : RideP.Driver σ) (DG : DriverG τ) (DR : Mem → τ → σ → Prop) {z : C2} {Ok : Prop}
  {DC : Mem → τ → Prop} {gate : Cell}

/-- **The H(0) body re-executes `layerRHW`** (head checks asserted; the host's value at the pivot is the running
claim plus the held claims weighted by their pauses; the pivot's next claim represented by `ot`; the held claims
updated). Every host round's count must be 3 or 4. -/
theorem layBodyRH_runs (hStart : StartHyp D DG DR c M z) (hEnd : EndHyp D DG DR c M Ok DC gate)
    (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) (κ L : ℕ) (hL : L < 24)
    (hcnt : ∀ h ∈ List.range 9, RideP.cntR kd P L h = 3 ∨ RideP.cntR kd P L h = 4)
    (q : ℕ) (claim : ClaimC) (hg : gate.val M = 1)
    (hpt : claim.point.length = κ - 4) (cl : KClaim E2) (hrep : ClaimRep M claim cl) {one : C2}
    (hz0 : z.val M = 0) (hone : one.val M = 1) (fs : List C2)
    (hfs : fs.map (ev2 M) = (List.range 7).map fun i ↦ cl.weights.getD (iotaPos i) 0)
    (lnG : List C2 → BM (List C2))
    (hln : ∀ rz : List C2, rz.length = 6 → Hs c M (lnG rz) fun W ↦
      W.map (ev2 M) = (List.range 25).map (Lvm6.KH.laneW cl.weights (rz.map (ev2 M))))
    (stC : StC τ) (hdc : DC M stC.d) :
    HsA c M (layBodyRH DG kd P κ L q claim gate z one fs lnG stC) fun o ↦
      DC M o.2.d ∧ o.1.point.length = κ - 4 ∧ OtS o.1.w ∧ (Ok → ∀ st, StRep DR M stC st →
        Runs M (layItems (RideP.hostItemsRH kd P κ L) q) (layerRHW D kd P κ L cl st)
          (fun res ↦ ClaimRep M o.1 res.1 ∧ StRep DR M o.2 res.2)) := by
  obtain ⟨hv, hmu, hpt', hw⟩ := hrep
  have hz' := ev2_zero hz0
  have hprod : ((List.range 47).map fun k ↦ ld2 (q + 2 * k)).map (ev2 M) = scal M q 47 := by
    rw [List.map_map]
    rfl
  unfold layBodyRH
  refine hsA_bind (hsA_of_hs (hs_projG hz0 claim.mu _ cl hmu _ hprod)) fun proj hproj ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_iotaT hz0 L hL fs cl.weights hfs)) fun iota hiota ↦ ?_
  refine hsA_bind (hsA_of_hs (hs2_sum _ _)) fun sm hsm ↦
    hsA_bind (hsA_of_hs (hs2_mul _ _ _)) fun e1 he1 ↦
    hsA_bind (hsA_of_hs (hs_g2Add _ _)) fun e1' he1' ↦
    hsA_bind (hsA_g2Assert e1' gate hg) fun _ hE1 ↦ ?_
  have hA : projectedF cl (scal M q 47) + iotaSF Shape.tape κ L cl * sumF cl.mu = cl.value := by
    have h0 : e1.val M = claim.value.val M := by
      rw [he1'] at hE1
      linear_combination hE1 - claim.value.val M * CharTwo.two_eq_zero (R := FE2)
    have h1 : ev2 M e1 = ev2 M claim.value := by simp only [ev2, h0]
    rw [iotaSF_tape κ L cl (by rw [← hpt', List.length_map, hpt]), ← hproj, ← hiota,
      ← hv, sumF_eq_sum, ← hmu, ← h1, he1, hsm, hz']
    ring
  refine hsA_bind (hsA_of_hs (hs_instG hz0 hone _)) fun mu' hmu' ↦
    hsA_bind (hsA_of_hs (hs2_sum _ _)) fun kap hkap ↦
    hsA_bind (hsA_of_hs (hs_hornerG hz0 _ _)) fun v0 hv0 ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_and2 (eqRounds6_runs (c := c) gC3 (by norm_num) (lB q) v0 claim.point)
    (hs_eqRounds6_len _ _ _))) fun vp hvp ↦ ?_
  refine hsA_bind (hsA_and2 (roundsGN_runs D DG DR hz' hStart hEnd P L (RideP.cntR kd P L) (List.range 9) hcnt
    (lC κ q) vp.1 [] stC hdc) (hsA_roundsGN_len DG z P L _ gate (List.range 9) (lC κ q) vp.1 [] stC))
    fun rr hrr ↦ ?_
  have hrl : rr.1.length = 9 := by rw [hrr.2]; simp
  have h6 : (rr.1.take 6).length = 6 := by simp [hrl]
  have h3 : (rr.1.drop 6).length = 3 := by simp [hrl]
  refine hsA_bind (hsA_of_hs (hln _ h6)) fun W hW ↦ ?_
  have hWf : ∀ l < 25, ev2 M (W.getD l z) = Lvm6.KH.laneW cl.weights ((rr.1.take 6).map (ev2 M)) l :=
    fun l hl ↦ by rw [Lvm6.QK.ev2_getDz hW hz', Lvm6.QK.getD_map_range _ hl]
  refine hsA_bind (hsA_of_hs (hs_bsumPG hz' rr.2.2.1 9 rr.1 _ _ rr.2.1)) fun v hvs ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_pivotG hz0 hone kap _ _ _ v W _ _ hWf h3)) fun pv ⟨hB, hv'⟩ ↦
    hsA_pure ⟨hrr.1.1, by show vp.2.length = κ - 4; rw [hvp.2, hpt], ⟨rr.1.take 6, pv.1, rfl, h6, ?_⟩,
      fun hok st hst ↦ ?_⟩
  · have := congrArg List.length hB
    simpa using this
  have e2m : scal M (lRH kd P κ L q) 2 = [ev2 M (ld2 (lRH kd P κ L q)), ev2 M (ld2 (lRH kd P κ L q + 2))] := by
    simp [scal, List.range_succ]
  have hbs : ((List.range (RideP.inflightAt P L).length).map fun j ↦
      ld2 (lRH kd P κ L q + 2 * 2 + 2 * j)).map (ev2 M) =
        scal M (lRH kd P κ L q + 2 * 2) (RideP.inflightAt P L).length := by
    rw [List.map_map]
    rfl
  have hkv : ev2 M kap = sumF (instWeightsF (ev2 M (ld2 (lA q + 1)))) := by
    rw [hkap, hz', zero_add, ← hmu', sumF_eq_sum]
  -- the program
  have hvp1 := hvp.1
  rw [hpt, hpt', hv0, hprod] at hvp1
  rw [hostItemsRH_eq]
  simp only [layItems_append]
  unfold layerRHW
  refine runs_bind (runs_e2Reads' M 47 q) fun product hp ↦ ?_
  subst hp
  refine runs_bind' (l₁ := []) (List.nil_append _).symm (runs_require' hA) fun _ _ ↦ ?_
  refine runs_bind (runs_e2Sample' M (by norm_num) _) fun s hs ↦ ?_
  subst hs
  refine runs_bind hvp1 fun vpr hvpr ↦ ?_
  beta_reduce
  rw [hvpr.1, hvpr.2, rideRoundsN_eq]
  refine runs_bind (hrr.1.2 hok st hst) fun x hx ↦ ?_
  beta_reduce
  rw [hx.1, ← hx.2.1, ← hx.2.2.1]
  unfold pivotRW
  rw [lay_E_add 2 (RideP.inflightAt P L).length]
  refine runs_bind' (List.append_assoc _ _ _) (runs_e2Reads' M 2 _) fun mm hm ↦ ?_
  subst hm
  refine runs_bind (runs_e2Reads' M _ _) fun bs hb ↦ ?_
  subst hb
  refine runs_bind' (l₂ := []) (List.append_nil _).symm (runs_e2Sample' M (by norm_num) _) fun β hβ ↦ ?_
  subst hβ
  refine runs_pure ⟨⟨?_, hmu', rfl, ?_⟩, hx.2.2.2.1, hx.2.2.2.2.1, fun r ↦ ?_⟩
  · show ev2 M pv.2 = _
    rw [hv', hvs, e2m, RideP.bsumP, ← hbs, ← List.map_drop]
    rfl
  · show wOf M (.ot (rr.1.take 6) pv.1) = _
    dsimp only [Lvm6.KH.pivotClaim]
    rw [e2m, ← List.map_take, ← List.map_drop, wOf_ot, hB, hkv]
    unfold Lvm6.KH.pivotW prodWG
    refine congrArg linearTransposeF (List.map_congr_left fun j hj ↦ ?_)
    have hj' : j < 1600 := List.mem_range.mp hj
    have hz64 : j % 64 < 2 ^ ((rr.1.take 6).map (ev2 M)).length := by
      rw [List.length_map, h6]; exact Nat.mod_lt _ (by norm_num)
    rw [eqAtG, Lvm.E2V.eqKernelF_getD, if_pos hz64, Lvm6.QK.getD_map_range _ (by omega)]
    rfl
  · have hf : (ev2 M ∘ rr.2.2.2.held) = x.2.2.2.held := funext hx.2.2.2.2.2
    dsimp only
    have e : layEnd (roundsItemsH kd P L) (layEnd (rep (κ - 4) (rnd 2 2)) (layEnd [.G 6] (layEnd [.E 47] q))) =
        lRH kd P κ L q := rfl
    rw [heldUpd_map (ev2 M), hbs, hf, e]
    unfold heldUpd RideP.heldOf
    split <;> rename_i h <;> simp only [h]

end Body

/-! ## The layer gadget on the carried weights -/

/-- The H(0) host layer with riders on the kinds of carried weights (`lt` after a `K` layer, `ot` after an `H`
layer; `first` fails). -/
def layWRH (DG : DriverG τ) (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) (κ L q : ℕ) (claim : ClaimC)
    (gate : Cell) (z one : C2) (stC : StC τ) : WRep → BM (ClaimC × StC τ)
  | .first _ => failG claim one gate >>= fun cl ↦ pure (cl, stC)
  | .lt pos β =>
    if pos.length = 11 then
      g2EqTab z [one] (pos.drop 6) >>= fun eL ↦ laneWG z β eL >>= fun B ↦
      halvesG z one (pos.take 6) >>= fun t ↦ eqHalvesG z t.1 t.2 >>= fun A ↦ ltIotaG z B A >>= fun fs ↦
        layBodyRH DG kd P κ L q claim gate z one fs (ltLanesG z one B t.1 t.2) stC
    else failG claim one gate >>= fun cl ↦ pure (cl, stC)
  | .ot a B =>
    if a.length = 6 then
      halvesG z one a >>= fun t ↦ eqHalvesG z t.1 t.2 >>= fun A ↦ ltIotaG z B A >>= fun fs ↦
        layBodyRH DG kd P κ L q claim gate z one fs (ltLanesG z one B t.1 t.2) stC
    else failG claim one gate >>= fun cl ↦ pure (cl, stC)

/-- **The H(0) host layer gadget with riders.** -/
def layerRGH (DG : DriverG τ) (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) (κ L q : ℕ) (claim : ClaimC)
    (gate : Cell) (stC : StC τ) : BM (ClaimC × StC τ) :=
  g2Zero (ld2 q) >>= fun z ↦ g2One z >>= fun one ↦ layWRH DG kd P κ L q claim gate z one stC claim.w

section Layer

variable (D : RideP.Driver σ) (DG : DriverG τ) (DR : Mem → τ → σ → Prop) {Ok : Prop}
  {DC : Mem → τ → Prop} {gate : Cell}

/-- **The H(0) host layer gadget re-executes `layerRHW`** on a claim carried as `lt` or `ot`; the next claim is
carried as `ot`. -/
theorem layerRGH_runs (hStart : ∀ z : C2, z.val M = 0 → StartHyp D DG DR c M z)
    (hEnd : EndHyp D DG DR c M Ok DC gate) (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) (κ L : ℕ) (hL : L < 24)
    (hcnt : ∀ h ∈ List.range 9, RideP.cntR kd P L h = 3 ∨ RideP.cntR kd P L h = 4) (q : ℕ)
    (claim : ClaimC) (hg : gate.val M = 1) (hpt : claim.point.length = κ - 4) (cl : KClaim E2)
    (hrep : ClaimRep M claim cl) (hlo : LtS claim.w ∨ OtS claim.w) (stC : StC τ) (hdc : DC M stC.d) :
    HsA c M (layerRGH DG kd P κ L q claim gate stC) fun o ↦
      DC M o.2.d ∧ o.1.point.length = κ - 4 ∧ OtS o.1.w ∧ (Ok → ∀ st, StRep DR M stC st →
        Runs M (layItems (RideP.hostItemsRH kd P κ L) q) (layerRHW D kd P κ L cl st)
          (fun res ↦ ClaimRep M o.1 res.1 ∧ StRep DR M o.2 res.2)) := by
  unfold layerRGH
  refine hsA_bind (hsA_of_hs (hs_g2Zero _)) fun z hz ↦ hsA_bind (hsA_of_hs (hs_g2One z)) fun one hone ↦ ?_
  rw [hz, add_zero] at hone
  have hw := hrep.2.2.2
  cases hcw : claim.w with
  | first rl =>
    exfalso
    rcases hlo with ⟨_, _, hl, _⟩ | ⟨_, _, hl, _⟩ <;> rw [hcw] at hl <;> exact WRep.noConfusion hl
  | lt pos β =>
    simp only [hcw, wOf] at hw
    simp only [layWRH]
    split_ifs with hl
    · have hav : ((pos.take 6).map (ev2 M)).length = 6 := by simp [hl]
      have hW : cl.weights = linearTransposeF (prodWG (eqAtG ((pos.map (ev2 M)).take 6))
          (laneWB (pos.map (ev2 M)) (ev2 M β))) := by
        rw [← hw, batchW_eq (p := pos.map (ev2 M)) (by simp [hl])]
      refine hsA_bind (hsA_of_hs (hs_tab hz hone _)) fun eL heL ↦
        hsA_bind (hsA_of_hs (hs_laneWG hz β pos eL heL)) fun B hB ↦
        hsA_bind (hsA_of_hs (hs_halvesG hz hone _)) fun t ht ↦
        hsA_bind (hsA_of_hs (hs_eqHalvesG hz hav t.1 t.2 ht.1 ht.2)) fun A hA ↦
        hsA_bind (hsA_of_hs (hs_ltIotaG hz B _ hB A _ hA)) fun fs hfs ↦ ?_
      refine layBodyRH_runs D DG DR (hStart z hz) hEnd kd P κ L hL hcnt q claim hg hpt cl hrep hz hone fs ?_ _
        (fun rz hrz ↦ hs_ltLanesG_W hz hone B _ hB hav t.1 t.2 ht.1 ht.2 _ (by rw [hW, List.map_take]) rz hrz)
        stC hdc
      rw [hfs, hW, List.map_take]
    · exfalso
      rcases hlo with ⟨pos', β', hpw, hpl⟩ | ⟨_, _, hl', _⟩
      · rw [hcw] at hpw
        cases hpw
        exact hl hpl
      · rw [hcw] at hl'
        exact WRep.noConfusion hl'
  | ot a B =>
    simp only [hcw] at hw
    simp only [layWRH]
    split_ifs with hl
    · have hav : (a.map (ev2 M)).length = 6 := by simp [hl]
      refine hsA_bind (hsA_of_hs (hs_halvesG hz hone _)) fun t ht ↦
        hsA_bind (hsA_of_hs (hs_eqHalvesG hz hav t.1 t.2 ht.1 ht.2)) fun A hA ↦
        hsA_bind (hsA_of_hs (hs_ltIotaG hz B _ rfl A _ hA)) fun fs hfs ↦ ?_
      refine layBodyRH_runs D DG DR (hStart z hz) hEnd kd P κ L hL hcnt q claim hg hpt cl hrep hz hone fs ?_ _
        (fun rz hrz ↦ hs_ltLanesG_W hz hone B _ rfl hav t.1 t.2 ht.1 ht.2 _ (by rw [← hw, wOf_ot]) rz hrz)
        stC hdc
      rw [hfs, ← hw, wOf_ot]
    · exfalso
      rcases hlo with ⟨_, _, hl', _⟩ | ⟨a', B', hpw, hal, -⟩
      · rw [hcw] at hl'
        exact WRep.noConfusion hl'
      · rw [hcw] at hpw
        cases hpw
        exact hl hal

end Layer

end Lvm6.QR

#print axioms Lvm6.QR.layBodyRH_runs
#print axioms Lvm6.QR.layerRGH_runs
