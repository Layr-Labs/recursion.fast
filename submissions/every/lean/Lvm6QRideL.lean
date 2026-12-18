-- New for M-c5 (C7 stage 2, package 5): the close with riders in flight (G4) and the host layer with riders (G6 per
-- layer), generic over the riders' driver.
import Lvm6QRideG

/-!
# The close with riders (G4) and the host layer (G6 per layer)

* **`bsumG`**: `acc ← μ_j·b_j + acc` over the riders in flight (`b_j` stream cells); **`hs_bsumG`**: its value is
  `acc + bsum`.
* **`heldUpd`**: the claims held at a crossing (the same function on cells and on values; `heldUpd_map`).
* **`roundsPart`**: the layer's position rounds with riders (layer 0: 8, then today's 3 vacuous rounds `sc4Vac`).
* **`layBodyR`**: `layBody` with the position rounds replaced by `roundsPart` and the final check asserted against
  `c + Σ μ_j b_j` (G4: `dot·m + acc = 0`, char 2), the held claims updated. **`layBodyR_runs`** re-executes
  `RideP.layerR`; the circuit facts (point length, `LtS`) hold unconditionally, `Runs` under `Ok`.
-/

set_option autoImplicit false

namespace Lvm6.QR

open LeanVM.Parameters (E2)
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr (Shape)
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.K Lvm6.KPack Lvm6.QK
open Lvm.Q1 (iotaPos)
open Lvm6 (Item rep rnd)

variable {σ τ : Type} {c : Ctx} {M : Mem}

theorem hsA_and2 {α : Type} {m : BM α} {P Q : α → Prop} (h1 : HsA c M m P) (h2 : HsA c M m Q) :
    HsA c M m fun o ↦ P o ∧ Q o := fun p hh ha ↦ ⟨h1 p hh ha, h2 p hh ha⟩

theorem hs_and2 {α : Type} {m : BM α} {P Q : α → Prop} (h1 : Hs c M m P) (h2 : Hs c M m Q) :
    Hs c M m fun o ↦ P o ∧ Q o := fun p hh ↦ ⟨h1 p hh, h2 p hh⟩

theorem hsA_true {α : Type} (m : BM α) : HsA c M m fun _ ↦ True := fun _ _ _ ↦ trivial

/-! ## G4 pieces -/

/-- `acc ← μ_j·b_j + acc` over the riders in flight. -/
def bsumG (z : C2) (actsC : List (Ride.Rider × C2)) : List Ride.Stretch → List C2 → C2 → BM C2
  | [], _, acc => pure acc
  | _ :: _, [], acc => pure acc
  | s :: fl, b :: bs, acc => g2Mul (muOfC z actsC s.r) b acc >>= fun a' ↦ bsumG z actsC fl bs a'

theorem hs_bsumG {z : C2} (hz : ev2 M z = 0) (actsC : List (Ride.Rider × C2)) :
    ∀ (fl : List Ride.Stretch) (bsC : List C2) (acc : C2), Hs c M (bsumG z actsC fl bsC acc) fun o ↦
      ev2 M o = ev2 M acc + (List.zipWith (fun (sx : Ride.Stretch) b ↦ RideP.muOf (actsV M actsC) sx.r * b)
        fl (bsC.map (ev2 M))).sum
  | [], _, acc => hs_pure (by simp)
  | _ :: _, [], acc => hs_pure (by simp)
  | s :: fl, b :: bs, acc => by
    simp only [bsumG]
    refine hs_bind (hs2_mul _ _ _) fun a' ha' ↦ hs_mono (hs_bsumG hz actsC fl bs a') fun o ho ↦ ?_
    rw [ho, ha', ev2_muOfC hz]
    simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons]
    ring

/-- The claims held after a crossing (`RideP.closeR`'s update, on any carrier). -/
def heldUpd {α : Type} (fl : List Ride.Stretch) (bs : List α) (old : Ride.Rider → α) (r : Ride.Rider) : α :=
  match (fl.zip bs).find? (fun p ↦ p.1.r == r) with
  | some p => p.2
  | none => old r

theorem heldUpd_map {α β : Type} (f : α → β) (old : Ride.Rider → α) (r : Ride.Rider) :
    ∀ (fl : List Ride.Stretch) (bs : List α), f (heldUpd fl bs old r) = heldUpd fl (bs.map f) (f ∘ old) r
  | [], _ => by simp [heldUpd]
  | _ :: _, [] => by simp [heldUpd]
  | s :: fl, b :: bs => by
    by_cases hs : s.r = r
    · simp [heldUpd, List.find?_cons, hs]
    · simpa [heldUpd, List.find?_cons, hs] using heldUpd_map f old r fl bs

theorem lay_E_add (n m a : ℕ) : layItems [.E (n + m)] a = layItems [.E n] a ++ layItems [.E m] (a + 2 * n) := by
  simp only [layItems, List.append_nil, List.range_add, List.map_append, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ ↦ ?_
  simp only [Function.comp_apply, LEv.e.injEq]
  ring

/-! ## The position rounds of a host layer -/

/-- The items of a host layer's position rounds with riders. -/
def roundsItems (P : List Ride.Stretch) (L : ℕ) : List Item :=
  if L = 0 then (List.range 8).flatMap (RideP.roundItemsR P L) ++ rep 3 (rnd 3 2)
  else (List.range 11).flatMap (RideP.roundItemsR P L)

theorem hostItemsR_eq (P : List Ride.Stretch) (κ L : ℕ) : RideP.hostItemsR P κ L =
    [.E 47] ++ ([.G 6] ++ (rep (κ - 4) (rnd 2 2) ++
      (roundsItems P L ++ ([.E (3 + (RideP.inflightAt P L).length)] ++ [.G 2])))) := rfl

/-- The program's position rounds of host layer `L` (as `RideP.layerR` writes them). -/
def ridePart (D : RideP.Driver σ) (P : List Ride.Stretch) (L : ℕ) (v : E2) (st : RideP.St σ) :
    VerifierProgram (List E2 × E2 × List (Ride.Rider × E2) × RideP.St σ) :=
  if L = 0 then
    RideP.rideRounds D P L (List.range 8) v [] st >>= fun rr =>
      vacRoundsE2 gC3 rr.2.1 4 3 >>= fun v => pure (rr.1 ++ v.1, v.2, rr.2.2.1, rr.2.2.2)
  else RideP.rideRounds D P L (List.range 11) v [] st

/-- **The position rounds of host layer `L` with riders** from lane `a`. -/
def roundsPart (DG : DriverG τ) (z : C2) (P : List Ride.Stretch) (L a : ℕ) (v : C2) (stC : StC τ) (gate : Cell) :
    BM (List C2 × C2 × List (Ride.Rider × C2) × StC τ) :=
  if L = 0 then
    roundsG DG z P L (List.range 8) a v [] stC gate >>= fun rr ↦
      sc4Vac z 3 (layEnd ((List.range 8).flatMap (RideP.roundItemsR P L)) a) rr.2.1 >>= fun vv ↦
        pure (rr.1 ++ vv.1, vv.2, rr.2.2.1, rr.2.2.2)
  else roundsG DG z P L (List.range 11) a v [] stC gate

theorem hsA_roundsG_len (DG : DriverG τ) (z : C2) (P : List Ride.Stretch) (L : ℕ) (gate : Cell) :
    ∀ (hs : List ℕ) (a : ℕ) (cC : C2) (actsC : List (Ride.Rider × C2)) (stC : StC τ),
    HsA c M (roundsG DG z P L hs a cC actsC stC gate) fun o ↦ o.1.length = hs.length
  | [], _, _, _, _ => hsA_pure rfl
  | h :: hs, a, cC, actsC, stC => by
    simp only [roundsG]
    exact hsA_bind (hsA_true _) fun r _ ↦ hsA_bind (hsA_roundsG_len DG z P L gate hs _ _ _ _) fun res hres ↦
      hsA_pure (by simp [hres])

section Layer

variable (D : RideP.Driver σ) (DG : DriverG τ) (DR : Mem → τ → σ → Prop) {z : C2} {Ok : Prop}
  {DC : Mem → τ → Prop} {gate : Cell}

theorem roundsPart_runs (hz0 : z.val M = 0) (hStart : StartHyp D DG DR c M z)
    (hEnd : EndHyp D DG DR c M Ok DC gate) (P : List Ride.Stretch) (L a : ℕ) (v : C2) (stC : StC τ)
    (hdc : DC M stC.d) :
    HsA c M (roundsPart DG z P L a v stC gate) fun o ↦ DC M o.2.2.2.d ∧ o.1.length = 11 ∧
      (Ok → ∀ st, StRep DR M stC st →
        Runs M (layItems (roundsItems P L) a) (ridePart D P L (ev2 M v) st)
          (fun res ↦ res.1 = o.1.map (ev2 M) ∧ ev2 M o.2.1 = res.2.1 ∧ actsV M o.2.2.1 = res.2.2.1 ∧
            StRep DR M o.2.2.2 res.2.2.2)) := by
  have hz := ev2_zero hz0
  unfold roundsPart ridePart roundsItems
  split_ifs with hL
  · refine hsA_bind (hsA_and2 (roundsG_runs D DG DR hz hStart hEnd P L _ a v [] stC hdc)
      (hsA_roundsG_len DG z P L gate _ a v [] stC)) fun rr hrr ↦ ?_
    refine hsA_bind (hsA_of_hs (hs_and2 (sc4Vac_runs (c := c) gC3 (by norm_num) hz0 3 _ rr.2.1)
      (hs_sc4Vac_pt hz0 3 _ rr.2.1))) fun vv hvv ↦ hsA_pure ⟨hrr.1.1, ?_, fun hok st hst ↦ ?_⟩
    · simp [hrr.2, hvv.2]
    · rw [layItems_append]
      refine runs_bind (hrr.1.2 hok st hst) fun x hx ↦ ?_
      beta_reduce
      rw [← hx.2.1]
      refine runs_bind' (l₂ := []) (List.append_nil _).symm hvv.1 fun y hy ↦
        runs_pure ⟨?_, hy.2.symm, hx.2.2.1, hx.2.2.2⟩
      show x.1 ++ y.1 = (rr.1 ++ vv.1).map (ev2 M)
      rw [hx.1, hy.1, List.map_append]
  · exact hsA_mono (hsA_and2 (roundsG_runs D DG DR hz hStart hEnd P L _ a v [] stC hdc)
      (hsA_roundsG_len DG z P L gate _ a v [] stC)) fun o ho ↦ ⟨ho.1.1, by simp [ho.2], ho.1.2⟩

end Layer

/-! ## The host layer's body -/

/-- The first lane of the close (after the position rounds). -/
abbrev lR (P : List Ride.Stretch) (κ L q : ℕ) : ℕ := layEnd (roundsItems P L) (lC κ q)

/-- **The host layer with riders on a claim** whose iota weights are `fs` and final-check weight is `dotG`. -/
def layBodyR (DG : DriverG τ) (P : List Ride.Stretch) (κ L q : ℕ) (claim : ClaimC) (gate : Cell) (z one : C2)
    (fs : List C2) (dotG : List C2 → BM C2) (stC : StC τ) : BM (ClaimC × StC τ) :=
  let prodC := (List.range 47).map fun k ↦ ld2 (q + 2 * k)
  let s := ld2 (lA q + 1)
  let r := lR P κ L q
  let m := (RideP.inflightAt P L).length
  let t0 := ld2 r
  let t1 := ld2 (r + 2)
  let t2 := ld2 (r + 4)
  let bsC := (List.range m).map fun j ↦ ld2 (r + 2 * 3 + 2 * j)
  let β := ld2 (layEnd [.E (3 + m)] r + 1)
  projG z claim.mu prodC >>= fun proj ↦
  iotaT z L fs >>= fun iota ↦
  g2Sum z claim.mu >>= fun sm ↦ g2Mul iota sm proj >>= fun e1 ↦ g2Add e1 claim.value >>= fun e1' ↦
  g2Assert e1' gate >>= fun _ ↦
  instG z one s >>= fun mu' ↦ g2Sum z mu' >>= fun kap ↦
  hornerG z s prodC >>= fun v0 ↦
  eqRounds6 (lB q) v0 claim.point >>= fun vp ↦
  roundsPart DG z P L (lC κ q) vp.1 stC gate >>= fun rr ↦
  dotG rr.1 >>= fun dot ↦
  g2Mul kap t0 z >>= fun kt0 ↦ g2Add kap t1 >>= fun k1 ↦ g2Mul k1 t2 kt0 >>= fun mm ↦
  bsumG z rr.2.2.1 (RideP.inflightAt P L) bsC rr.2.1 >>= fun acc ↦
  g2Mul dot mm acc >>= fun e2 ↦ g2Assert e2 gate >>= fun _ ↦
  g2Mul β t2 t1 >>= fun tt ↦ g2Mul β tt t0 >>= fun v' ↦
  pure (⟨v', mu', vp.2, .lt rr.1 β⟩,
    { rr.2.2.2 with held := heldUpd (RideP.inflightAt P L) bsC rr.2.2.2.held })

section Body

variable (D : RideP.Driver σ) (DG : DriverG τ) (DR : Mem → τ → σ → Prop) {z : C2} {Ok : Prop}
  {DC : Mem → τ → Prop} {gate : Cell}

/-- **G4 and G6 per layer: the body re-executes `layerR`** (head checks asserted, the close asserted against
`c + Σ μ b`, the held claims updated). -/
theorem layBodyR_runs (hStart : StartHyp D DG DR c M z) (hEnd : EndHyp D DG DR c M Ok DC gate)
    (P : List Ride.Stretch) (κ L : ℕ) (hL : L < 24) (q : ℕ) (claim : ClaimC) (hg : gate.val M = 1)
    (hpt : claim.point.length = κ - 4) (cl : KClaim E2) (hrep : ClaimRep M claim cl) {one : C2}
    (hz0 : z.val M = 0) (hone : one.val M = 1) (fs : List C2)
    (hfs : fs.map (ev2 M) = (List.range 7).map fun i ↦ cl.weights.getD (iotaPos i) 0)
    (dotG : List C2 → BM C2)
    (hdot : ∀ lp : List C2, lp.length = 11 → Hs c M (dotG lp) fun d ↦
      ev2 M d = dotF ((eqKernelF (lp.map (ev2 M))).take LeanVM.Protocol.Verifier.keccakBits) cl.weights)
    (stC : StC τ) (hdc : DC M stC.d) :
    HsA c M (layBodyR DG P κ L q claim gate z one fs dotG stC) fun o ↦
      DC M o.2.d ∧ o.1.point.length = κ - 4 ∧ LtS o.1.w ∧ (Ok → ∀ st, StRep DR M stC st →
        Runs M (layItems (RideP.hostItemsR P κ L) q) (RideP.layerR D P κ L cl st)
          (fun res ↦ ClaimRep M o.1 res.1 ∧ StRep DR M o.2 res.2)) := by
  obtain ⟨hv, hmu, hpt', hw⟩ := hrep
  have hz' := ev2_zero hz0
  have hprod : ((List.range 47).map fun k ↦ ld2 (q + 2 * k)).map (ev2 M) = scal M q 47 := by
    rw [List.map_map]
    rfl
  unfold layBodyR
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
  refine hsA_bind (roundsPart_runs D DG DR hz0 hStart hEnd P L (lC κ q) vp.1 stC hdc) fun rr hrr ↦ ?_
  refine hsA_bind (hsA_of_hs (hdot rr.1 hrr.2.1)) fun dot hdt ↦ ?_
  refine hsA_bind (hsA_of_hs (hs2_mul _ _ _)) fun kt0 hkt0 ↦
    hsA_bind (hsA_of_hs (hs2_add _ _)) fun k1 hk1 ↦
    hsA_bind (hsA_of_hs (hs2_mul _ _ _)) fun mm hmm ↦
    hsA_bind (hsA_of_hs (hs_bsumG hz' rr.2.2.1 _ _ rr.2.1)) fun acc hacc ↦
    hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun e2 he2 ↦
    hsA_bind (hsA_g2Assert e2 gate hg) fun _ hE2 ↦
    hsA_bind (hsA_of_hs (hs2_mul _ _ _)) fun tt htt ↦
    hsA_bind (hsA_of_hs (hs2_mul _ _ _)) fun v' hv' ↦
      hsA_pure ⟨hrr.1, by show vp.2.length = κ - 4; rw [hvp.2, hpt], ⟨rr.1, _, rfl, hrr.2.1⟩,
        fun hok st hst ↦ ?_⟩
  have h0 : dot.val M * mm.val M = acc.val M := by
    rw [he2] at hE2
    linear_combination hE2 - acc.val M * CharTwo.two_eq_zero (R := FE2)
  have hB0 : ev2 M dot * ev2 M mm = ev2 M acc := by simp only [ev2, ← FE2.fe2_mul_eq, h0]
  have e3 : scal M (lR P κ L q) 3 = [ev2 M (ld2 (lR P κ L q)), ev2 M (ld2 (lR P κ L q + 2)),
      ev2 M (ld2 (lR P κ L q + 4))] := by
    simp [scal, List.range_succ]
  have hbs : ((List.range (RideP.inflightAt P L).length).map fun j ↦
      ld2 (lR P κ L q + 2 * 3 + 2 * j)).map (ev2 M) = scal M (lR P κ L q + 2 * 3) (RideP.inflightAt P L).length := by
    rw [List.map_map]
    rfl
  -- the program
  have hvp1 := hvp.1
  rw [hpt, hpt', hv0, hprod] at hvp1
  rw [hostItemsR_eq]
  simp only [layItems_append]
  unfold RideP.layerR
  refine runs_bind (runs_e2Reads' M 47 q) fun product hp ↦ ?_
  subst hp
  refine runs_bind' (l₁ := []) (List.nil_append _).symm (runs_require' hA) fun _ _ ↦ ?_
  refine runs_bind (runs_e2Sample' M (by norm_num) _) fun s hs ↦ ?_
  subst hs
  refine runs_bind hvp1 fun vpr hvpr ↦ ?_
  beta_reduce
  rw [hvpr.1, hvpr.2]
  refine runs_bind (hrr.2.2 hok st hst) fun x hx ↦ ?_
  beta_reduce
  rw [hx.1, ← hx.2.1, ← hx.2.2.1]
  unfold RideP.closeR
  rw [lay_E_add 3 (RideP.inflightAt P L).length]
  refine runs_bind' (List.append_assoc _ _ _) (runs_e2Reads' M 3 _) fun t ht ↦ ?_
  subst ht
  refine runs_bind (runs_e2Reads' M _ _) fun bs hb ↦ ?_
  subst hb
  have hB : dotF ((eqKernelF (rr.1.map (ev2 M))).take LeanVM.Protocol.Verifier.keccakBits) cl.weights *
      (sumF (instWeightsF (ev2 M (ld2 (lA q + 1)))) * (scal M (lR P κ L q) 3).getD 0 0 +
        (sumF (instWeightsF (ev2 M (ld2 (lA q + 1)))) + (scal M (lR P κ L q) 3).getD 1 0) *
          (scal M (lR P κ L q) 3).getD 2 0) =
      ev2 M rr.2.1 + RideP.bsum P L (actsV M rr.2.2.1)
        (scal M (lR P κ L q + 2 * 3) (RideP.inflightAt P L).length) := by
    rw [e3, RideP.bsum, ← hbs, ← hacc, ← hB0, hdt, hmm, hk1, hkt0, hkap, hz', hmu', sumF_eq_sum]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    ring
  refine runs_bind' (l₁ := []) (List.nil_append _).symm (runs_require' ?hreq) fun _ _ ↦ ?_
  · convert hB using 2
  refine runs_bind' (l₂ := []) (List.append_nil _).symm (runs_e2Sample' M (by norm_num) _) fun β hβ ↦ ?_
  subst hβ
  refine runs_pure ⟨⟨?_, hmu', rfl, ?_⟩, hx.2.2.2.1, hx.2.2.2.2.1, fun r ↦ ?_⟩
  · rw [hv', htt, e3]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    ring
  · simp only [wOf]
  · have hf : (ev2 M ∘ rr.2.2.2.held) = x.2.2.2.held := funext hx.2.2.2.2.2
    dsimp only
    rw [heldUpd_map (ev2 M), hbs, hf]
    unfold heldUpd
    split <;> rename_i h <;> simp only [h]

end Body

end Lvm6.QR
