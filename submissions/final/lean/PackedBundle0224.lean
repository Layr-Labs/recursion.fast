import Lvm6VPhiRK

import PackedBundle0154
import PackedBundle0220Part1
import PackedBundle0212
import PackedBundle0208
import PackedBundle0209
import PackedBundle0204
import PackedBundle0172
import PackedBundle0181

section ScopeLvm6QKLay
-- New for lvm6 (WP CB-L). One normalized zero-RMFE Keccak GKR layer in the node circuit
-- (FORMAT6 §6.2 row 8, K0's `layer6`) as a straight-line `BM` gadget, its HAR
-- (`LayerHarStmt layer6G`), the 12 layers chained (`layers6G`), and the multi-segment
-- (`D = 3, S = 8`, zero-RMFE) sponge layers (`layer6MultiG`, `layers6MultiG`).

/-!
# One Keccak layer (generator and HAR)

Lanes of a zero-RMFE layer from `q` (`P18.layerTape κ` = `(κ+1)×R(2,2) 11×R(3,2) E(3) G(2)`):
the eq rounds from `q`; the position rounds from `lC κ q`; `t₀ t₁ t₂` at `lD κ q`; `β` at
`lE κ q + 1`. The next layer starts at `layEnd (P18.layerTape κ) q`.

* **`layBody`**: the layer on a claim whose seven iota weights `W(2^i − 1)` are `fs` and whose
  final-check weight is computed by `dotG`: `value + ι`, `eqRounds6`, `sc4 11`, the asserted final
  check, the next value. **`layBody_har`**.
* **`layer6G`**: dispatches on the claim's weights (`WRep`): `first rl` (lane table, `x^z`
  constants) or `lt pos β` (lane weights `laneWB`, the slice table, flip forms, the rotated-sum
  tables); an `lt` claim whose `pos` is not 11 long gets a failing assertion (`failG`).
  **`layer6G_har : LayerHarStmt layer6G`**.
* **`layers6G κ q claim gate`**: the 12 layers (steps `0 … 11`), each `layEnd (P18.layerTape κ)`
  lanes after the last; **`layers6G_runs`**: it re-executes `layers6 κ (List.range 12)` on
  `rep 12 (P18.layerTape κ)` and hands on an `lt` claim with 11 position cells.
* **`layer6MultiG`**, **`layers6MultiG`**: the zero-RMFE multi-segment (`D = 3, S = 8`) twin.
-/

set_option autoImplicit false

namespace Lvm6.QK

open LeanVM.Parameters (E2)
open LeanVM.Protocol.KeccakGkr (Shape)
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.K Lvm6.KPack
open Lvm.Q1 (iotaPos)
open Lvm6 (Item rep rnd)

variable {c : Ctx} {M : Mem}

/-! ## Lanes and the program side (zero-midstate zero-RMFE `D = 24, S = 1`) -/

/-- The nonce lane of `s` (its answer one lane on). -/
abbrev lA (q : ℕ) : ℕ := layEnd [.E 47] q
/-- The first pack round (`E 47`, `G 6`). -/
abbrev lB (q : ℕ) : ℕ := layEnd [.G 6] (lA q)
/-- The first position round (`κ − 4` eq rounds from `lB q`). -/
abbrev lC (κ q : ℕ) : ℕ := layEnd (rep (κ - 4) (rnd 2 2)) (lB q)
/-- `t₀`. -/
abbrev lD (κ q : ℕ) : ℕ := layEnd (rep 11 (rnd 3 2)) (lC κ q)
/-- The nonce lane of `β`. -/
abbrev lE (κ q : ℕ) : ℕ := layEnd [.E 3] (lD κ q)

theorem lay_layer (κ : ℕ) : P18.layerTape κ =
    [.E 47] ++ ([.G 6] ++ (rep (κ - 4) (rnd 2 2) ++ (rep 11 (rnd 3 2) ++ ([.E 3] ++ [.G 2])))) := by
  simp only [Lvm6.Shape.layerTape, List.append_assoc]
  rfl

/-- A `require` that holds reads nothing (its decision procedure taken from the program). -/
theorem runs_require' {c : Prop} {inst : Decidable c} (hc : c) :
    Runs M [] (@LeanVM.Protocol.Compile.VerifierProgram.require c inst) fun _ ↦ True :=
  fun _ evs he ↦ by
    cases he
    exact ⟨(), by simp [LeanVM.Protocol.Compile.VerifierProgram.require, hc,
      LeanVM.Protocol.Compile.VerifierProgram.after], trivial⟩

/-- **The layer's tail on the stream** (`t₀ t₁ t₂` from `r`, the final check, `β`). -/
theorem runs_layerTail (M : Mem) (cl : KClaim E2) (s : E2) (pt' lpv : List E2) (fin : E2) (r : ℕ)
    (hB : dotF ((eqKernelF lpv).take LeanVM.Protocol.Verifier.keccakBits) cl.weights *
      (sumF (instWeightsF s) * ev2 M (ld2 r) + (sumF (instWeightsF s) + ev2 M (ld2 (r + 2))) *
        ev2 M (ld2 (r + 4))) = fin) :
    Runs M (layItems [.E 3] r ++ layItems [.G 2] (layEnd [.E 3] r)) (layerTailE2N cl s pt' (lpv, fin))
      (fun cl' ↦ cl' = ⟨ev2 M (ld2 r) + ev2 M (ld2 (layEnd [.E 3] r + 1)) * (ev2 M (ld2 (r + 2)) +
        ev2 M (ld2 (layEnd [.E 3] r + 1)) * ev2 M (ld2 (r + 4))), instWeightsF s, pt',
        linearTransposeF (batchWF lpv (ev2 M (ld2 (layEnd [.E 3] r + 1))))⟩) := by
  have e : scal M r 3 = [ev2 M (ld2 r), ev2 M (ld2 (r + 2)), ev2 M (ld2 (r + 4))] := by
    simp [scal, List.range_succ]
  unfold layerTailE2N
  refine runs_bind (runs_e2Reads' M 3 r) fun t ht ↦ ?_
  rw [ht, e]
  refine runs_bind' (l₁ := []) (List.nil_append _).symm (runs_require' hB) fun _ _ ↦ ?_
  refine runs_bind' (l₂ := []) (List.append_nil _).symm (runs_e2Sample' M (by norm_num) _)
    fun β hβ ↦ runs_pure ?_
  subst hβ
  rfl

/-- **`layer6` on the stream** (`16:1` RMFE `Shape.tape`), from the two checks and two sumchecks. -/
theorem runs_layer6 (M : Mem) (κ step q : ℕ) (cl : KClaim E2)
    (hA : projectedF cl (scal M q 47) + iotaSF Shape.tape κ step cl * sumF cl.mu = cl.value)
    (v1 : E2) (pt' : List E2)
    (hpack : Runs M (layItems (rep (κ - 4) (rnd 2 2)) (lB q))
      (packRoundsN gC3 cl.point (polyEvalF (scal M q 47) (ev2 M (ld2 (lA q + 1)))))
      (fun res ↦ res.1 = v1 ∧ res.2 = pt'))
    (lpv : List E2) (fin : E2)
    (hsc : Runs M (layItems (rep 11 (rnd 3 2)) (lC κ q)) (sumcheckE2 gC3 v1 4 (List.replicate 11 none))
      (fun res ↦ res.1 = lpv ∧ res.2 = fin))
    (hB : dotF ((eqKernelF lpv).take LeanVM.Protocol.Verifier.keccakBits) cl.weights *
      (sumF (instWeightsF (ev2 M (ld2 (lA q + 1)))) * ev2 M (ld2 (lD κ q)) +
        (sumF (instWeightsF (ev2 M (ld2 (lA q + 1)))) + ev2 M (ld2 (lD κ q + 2))) *
          ev2 M (ld2 (lD κ q + 4))) = fin) :
    Runs M (layItems (P18.layerTape κ) q) (layer6 κ step cl) (fun cl' ↦ cl' =
      ⟨ev2 M (ld2 (lD κ q)) + ev2 M (ld2 (lE κ q + 1)) * (ev2 M (ld2 (lD κ q + 2)) +
        ev2 M (ld2 (lE κ q + 1)) * ev2 M (ld2 (lD κ q + 4))), instWeightsF (ev2 M (ld2 (lA q + 1))),
        pt', linearTransposeF (batchWF lpv (ev2 M (ld2 (lE κ q + 1))))⟩) := by
  rw [lay_layer]
  simp only [layItems_append]
  unfold layer6
  refine runs_bind (runs_e2Reads' M 47 q) fun product hprod ↦ ?_
  subst hprod
  refine runs_bind' (l₁ := []) (List.nil_append _).symm (runs_require' hA) fun _ _ ↦ ?_
  refine runs_bind (runs_e2Sample' M (by norm_num) _) fun s hs ↦ ?_
  subst hs
  refine runs_bind hpack fun vp hvp ↦ ?_
  rw [hvp.1, hvp.2]
  refine runs_bind hsc fun lv hlv ↦ ?_
  obtain rfl : lv = (lpv, fin) := Prod.ext hlv.1 hlv.2
  exact runs_layerTail M cl (ev2 M (ld2 (lA q + 1))) pt' lpv fin (lD κ q) hB

/-! ## Lengths of the round gadgets' outputs -/

theorem hs_eqRounds6_len : ∀ (q : ℕ) (value : C2) (rs : List C2),
    Hs c M (eqRounds6 q value rs) fun o ↦ o.2.length = rs.length
  | _, _, [] => hs_pure rfl
  | q, value, r :: rs => hs_bind (hs_eqRound6 q value r) fun rc _ ↦
    hs_bind (hs_eqRounds6_len (q + 14) rc.2 rs) fun res hres ↦ hs_pure (by simp [hres])

theorem hs_sc4_len : ∀ (R q : ℕ) (claim : C2), Hs c M (sc4 R q claim) fun o ↦ o.1.length = R
  | 0, _, _ => hs_pure rfl
  | R + 1, q, claim => hs_bind (hs_sc4Round q claim) fun rc _ ↦
    hs_bind (hs_sc4_len R (q + 16) rc.2) fun res hres ↦ hs_pure (by simp [hres])

/-! ## The layer's body -/

/-- **The zero-midstate `16:1` RMFE layer on a claim** whose iota weights are `fs` and final-check weight is `dotG`. -/
def layBody (κ step q : ℕ) (claim : ClaimC) (gate : Cell) (z one : C2) (fs : List C2)
    (dotG : List C2 → BM C2) : BM ClaimC :=
  let prodC := (List.range 47).map fun k ↦ ld2 (q + 2 * k)
  let s := ld2 (lA q + 1)
  let t0 := ld2 (lD κ q)
  let t1 := ld2 (lD κ q + 2)
  let t2 := ld2 (lD κ q + 4)
  let β := ld2 (lE κ q + 1)
  projG z claim.mu prodC >>= fun proj ↦
  iotaT z step fs >>= fun iota ↦
  g2Sum z claim.mu >>= fun sm ↦ g2Mul iota sm proj >>= fun e1 ↦ g2Add e1 claim.value >>= fun e1' ↦
  g2Assert e1' gate >>= fun _ ↦
  instG z one s >>= fun mu' ↦ g2Sum z mu' >>= fun kap ↦
  hornerG z s prodC >>= fun v0 ↦
  eqRounds6 (lB q) v0 claim.point >>= fun vp ↦
  sc4 11 (lC κ q) vp.1 >>= fun lc ↦
  dotG lc.1 >>= fun dot ↦
  g2Mul kap t0 z >>= fun kt0 ↦ g2Add kap t1 >>= fun k1 ↦ g2Mul k1 t2 kt0 >>= fun m ↦
  g2Mul dot m lc.2 >>= fun e2 ↦ g2Assert e2 gate >>= fun _ ↦
  g2Mul β t2 t1 >>= fun tt ↦ g2Mul β tt t0 >>= fun v' ↦
  pure ⟨v', mu', vp.2, .lt lc.1 β⟩

/-- An `lt` claim with 11 position cells. -/
abbrev LtS (w : WRep) : Prop := ∃ pos β, w = .lt pos β ∧ pos.length = 11

/-- **The body re-executes `layer6`**, both checks included. -/
theorem layBody_har (κ : ℕ) (step : ℕ) (hstep : step < 24) (q : ℕ) (claim : ClaimC)
    (gate : Cell) (hg : gate.val M = 1) (hpt : claim.point.length = κ - 4) (cl : KClaim E2)
    (hrep : ClaimRep M claim cl) {z one : C2} (hz : z.val M = 0) (hone : one.val M = 1) (fs : List C2)
    (hfs : fs.map (ev2 M) = (List.range 7).map fun i ↦ cl.weights.getD (iotaPos i) 0)
    (dotG : List C2 → BM C2)
    (hdot : ∀ lp : List C2, lp.length = 11 → Hs c M (dotG lp) fun d ↦
      ev2 M d = dotF ((eqKernelF (lp.map (ev2 M))).take LeanVM.Protocol.Verifier.keccakBits) cl.weights) :
    HsA c M (layBody κ step q claim gate z one fs dotG) fun o ↦
      Runs M (layItems (P18.layerTape κ) q) (layer6 κ step cl)
        (fun cl' ↦ ClaimRep M o cl' ∧ o.point.length = κ - 4 ∧ LtS o.w) := by
  obtain ⟨hv, hmu, hpt', -⟩ := hrep
  have hz' := ev2_zero hz
  have hprod : ((List.range 47).map fun k ↦ ld2 (q + 2 * k)).map (ev2 M) = scal M q 47 := by
    rw [List.map_map]
    rfl
  unfold layBody
  refine hsA_bind (hsA_of_hs (hs_projG hz claim.mu _ cl hmu _ hprod)) fun proj hproj ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_iotaT hz step hstep fs cl.weights hfs)) fun iota hiota ↦ ?_
  refine hsA_bind (hsA_of_hs (hs2_sum _ _)) fun sm hsm ↦
    hsA_bind (hsA_of_hs (hs2_mul _ _ _)) fun e1 he1 ↦
    hsA_bind (hsA_of_hs (hs_g2Add _ _)) fun e1' he1' ↦
    hsA_bind (hsA_g2Assert e1' gate hg) fun _ hE1 ↦ ?_
  have hA : projectedF cl (scal M q 47) + iotaSF Shape.tape κ step cl * sumF cl.mu = cl.value := by
    have h0 : e1.val M = claim.value.val M := by
      rw [he1'] at hE1
      linear_combination hE1 - claim.value.val M * CharTwo.two_eq_zero (R := FE2)
    have h1 : ev2 M e1 = ev2 M claim.value := by simp only [ev2, h0]
    rw [iotaSF_tape κ step cl (by rw [← hpt', List.length_map, hpt]), ← hproj, ← hiota,
      ← hv, sumF_eq_sum, ← hmu, ← h1, he1, hsm, hz']
    ring
  refine hsA_bind (hsA_of_hs (hs_instG hz hone _)) fun mu' hmu' ↦
    hsA_bind (hsA_of_hs (hs2_sum _ _)) fun kap hkap ↦
    hsA_bind (hsA_of_hs (hs_hornerG hz _ _)) fun v0 hv0 ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_and (eqRounds6_runs (c := c) gC3 (by norm_num) (lB q) v0 claim.point)
    (hs_eqRounds6_len _ _ _))) fun vp ⟨hvp, hvpl⟩ ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_and (sc4_runs (c := c) gC3 (by norm_num) 11 (lC κ q) vp.1)
    (hs_sc4_len _ _ _))) fun lc ⟨hlc, hlcl⟩ ↦ ?_
  refine hsA_bind (hsA_of_hs (hdot lc.1 hlcl)) fun dot hdt ↦ ?_
  refine hsA_bind (hsA_of_hs (hs2_mul _ _ _)) fun kt0 hkt0 ↦
    hsA_bind (hsA_of_hs (hs2_add _ _)) fun k1 hk1 ↦
    hsA_bind (hsA_of_hs (hs2_mul _ _ _)) fun m hm ↦
    hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun e2 he2 ↦
    hsA_bind (hsA_g2Assert e2 gate hg) fun _ hE2 ↦
    hsA_bind (hsA_of_hs (hs2_mul _ _ _)) fun tt htt ↦
    hsA_bind (hsA_of_hs (hs2_mul _ _ _)) fun v' hv' ↦ hsA_pure ?_
  have hB : dotF ((eqKernelF (lc.1.map (ev2 M))).take LeanVM.Protocol.Verifier.keccakBits) cl.weights *
      (sumF (instWeightsF (ev2 M (ld2 (lA q + 1)))) * ev2 M (ld2 (lD κ q)) +
        (sumF (instWeightsF (ev2 M (ld2 (lA q + 1)))) + ev2 M (ld2 (lD κ q + 2))) *
          ev2 M (ld2 (lD κ q + 4))) = ev2 M lc.2 := by
    have h0 : dot.val M * m.val M = lc.2.val M := by
      rw [he2] at hE2
      linear_combination hE2 - lc.2.val M * CharTwo.two_eq_zero (R := FE2)
    have h1 : ev2 M dot * ev2 M m = ev2 M lc.2 := by simp only [ev2, ← FE2.fe2_mul_eq, h0]
    rw [← h1, hdt, hm, hk1, hkt0, hkap, hz', hmu', sumF_eq_sum]
    ring
  rw [hpt, hpt', hv0, hprod] at hvp
  refine runs_mono (runs_layer6 M κ step q cl hA _ _ hvp _ _ hlc hB) fun cl' hcl' ↦ ?_
  subst hcl'
  refine ⟨⟨?_, hmu', rfl, rfl⟩, by show vp.2.length = κ - 4; rw [hvpl, hpt], lc.1, _, rfl, hlcl⟩
  show ev2 M v' = ev2 M (ld2 (lD κ q)) + ev2 M (ld2 (lE κ q + 1)) *
    (ev2 M (ld2 (lD κ q + 2)) + ev2 M (ld2 (lE κ q + 1)) * ev2 M (ld2 (lD κ q + 4)))
  rw [hv', htt]
  ring

/-! ## The layer gadget -/

/-- The layer on the two kinds of carried weights. -/
def layW (κ step q : ℕ) (claim : ClaimC) (gate : Cell) (z one : C2) : WRep → BM ClaimC
  | .first rl =>
    g2EqTab z [one] rl >>= fun B ↦ firstIotaG z B >>= fun fs ↦
      layBody κ step q claim gate z one fs (firstDotG z one B)
  | .lt pos β =>
    if pos.length = 11 then
      g2EqTab z [one] (pos.drop 6) >>= fun eL ↦ laneWG z β eL >>= fun B ↦
      g2EqTab z [one] (pos.take 6) >>= fun A ↦ ltIotaG z B A >>= fun fs ↦
        layBody κ step q claim gate z one fs (ltDotG z one B (pos.take 6))
    else failG claim one gate

/-- **The layer gadget** (`G κ step q claim gate` of `LayerHarStmt`). -/
def layer6G (κ step q : ℕ) (claim : ClaimC) (gate : Cell) : BM ClaimC :=
  g2Zero (ld2 q) >>= fun z ↦ g2One z >>= fun one ↦ layW κ step q claim gate z one claim.w

/-- **The layer gadget re-executes `layer6`** and hands on an `lt` claim with 11 position cells. -/
theorem layer6G_har' (κ : ℕ) (_hκ : 5 ≤ κ) (step : ℕ) (hstep : step < 24) (q : ℕ) (claim : ClaimC)
    (gate : Cell) (hg : gate.val M = 1) (hpt : claim.point.length = κ - 4) (cl : KClaim E2)
    (hrep : ClaimRep M claim cl) :
    HsA c M (layer6G κ step q claim gate) fun o ↦
      Runs M (layItems (P18.layerTape κ) q) (layer6 κ step cl)
        (fun cl' ↦ ClaimRep M o cl' ∧ o.point.length = κ - 4 ∧ LtS o.w) := by
  unfold layer6G
  refine hsA_bind (hsA_of_hs (hs_g2Zero _)) fun z hz ↦ hsA_bind (hsA_of_hs (hs_g2One z)) fun one hone ↦ ?_
  rw [hz, add_zero] at hone
  have hw := hrep.2.2.2
  cases hcw : claim.w with
  | first rl =>
    simp only [hcw, wOf] at hw
    simp only [layW]
    refine hsA_bind (hsA_of_hs (hs_tab hz hone rl)) fun B hB ↦
      hsA_bind (hsA_of_hs (hs_firstIotaG hz B _ hB)) fun fs hfs ↦ ?_
    refine layBody_har κ step hstep q claim gate hg hpt cl hrep hz hone fs ?_ _ fun lp hlp ↦
      hs_mono (hs_firstDotG hz hone B _ hB lp hlp) fun d hd ↦ ?_
    · rw [hfs, ← hw, firstW_eq]
    · rw [hd, ← hw, firstW_eq]
  | lt pos β =>
    simp only [hcw, wOf] at hw
    simp only [layW]
    split_ifs with hl
    · have hW : cl.weights = linearTransposeF (Lvm.Q1.prodWG (Lvm.Q1.eqAtG ((pos.map (ev2 M)).take 6))
          (laneWB (pos.map (ev2 M)) (ev2 M β))) := by
        rw [← hw, batchW_eq (p := pos.map (ev2 M)) (by simp [hl])]
      refine hsA_bind (hsA_of_hs (hs_tab hz hone _)) fun eL heL ↦
        hsA_bind (hsA_of_hs (hs_laneWG hz β pos eL heL)) fun B hB ↦
        hsA_bind (hsA_of_hs (hs_tab hz hone _)) fun A hA ↦
        hsA_bind (hsA_of_hs (hs_ltIotaG hz B _ hB A _ hA)) fun fs hfs ↦ ?_
      refine layBody_har κ step hstep q claim gate hg hpt cl hrep hz hone fs ?_ _ fun lp hlp ↦
        hs_mono (hs_ltDotG hz hone B _ hB (pos.take 6) (by simp [hl]) lp hlp) fun d hd ↦ ?_
      · rw [hfs, hW, List.map_take]
      · rw [hd, hW, List.map_take]
    · exact hsA_failG hone hg

/-! ## The 24 layers -/

/-- The layers `steps`, each `layEnd (P18.layerTape κ)` lanes after the last. -/
def laysG (κ : ℕ) : List ℕ → ℕ → ClaimC → Cell → BM ClaimC
  | [], _, claim, _ => pure claim
  | step :: steps, q, claim, gate =>
    layer6G κ step q claim gate >>= fun o ↦ laysG κ steps (layEnd (P18.layerTape κ) q) o gate

/-- **The 24 layers** of the zero-midstate `16:1` RMFE tree (steps `0 … 23`), lanes from `q`. -/
def layers6G (κ q : ℕ) (claim : ClaimC) (gate : Cell) : BM ClaimC := laysG κ (List.range 24) q claim gate

theorem laysG_runs (κ : ℕ) (hκ : 5 ≤ κ) : ∀ (steps : List ℕ) (q : ℕ) (claim : ClaimC) (gate : Cell),
    (∀ s ∈ steps, s < 24) → gate.val M = 1 → claim.point.length = κ - 4 →
      ∀ cl : KClaim E2, ClaimRep M claim cl →
        HsA c M (laysG κ steps q claim gate) fun o ↦
          Runs M (layItems (rep steps.length (P18.layerTape κ)) q) (layers6 κ steps cl)
            (fun cl' ↦ ClaimRep M o cl' ∧ o.point.length = κ - 4 ∧ (LtS claim.w ∨ steps ≠ [] → LtS o.w))
  | [], _, _, _, _, _, hpt, _, hrep =>
    hsA_pure (runs_pure ⟨hrep, hpt, fun h ↦ h.elim id fun h' ↦ absurd rfl h'⟩)
  | step :: steps, q, claim, gate, hs, hg, hpt, cl, hrep => by
    simp only [laysG]
    refine hsA_bind (layer6G_har' κ hκ step (hs step (by simp)) q claim gate hg hpt cl hrep) fun o ho ↦ ?_
    have hrest : HsA c M (laysG κ steps (layEnd (P18.layerTape κ) q) o gate) fun o2 ↦
        ∀ cl', (ClaimRep M o cl' ∧ o.point.length = κ - 4 ∧ LtS o.w) →
          Runs M (layItems (rep steps.length (P18.layerTape κ)) (layEnd (P18.layerTape κ) q))
            (layers6 κ steps cl')
            (fun cl'' ↦ ClaimRep M o2 cl'' ∧ o2.point.length = κ - 4 ∧
              (LtS claim.w ∨ step :: steps ≠ [] → LtS o2.w)) := by
      intro p hh ha cl' ⟨h1, h2, h3⟩
      exact runs_mono (laysG_runs κ hκ steps _ o gate (fun s hs' ↦ hs s (List.mem_cons_of_mem _ hs')) hg h2
        cl' h1 p hh ha) fun _ ⟨r1, r2, r3⟩ ↦ ⟨r1, r2, fun _ ↦ r3 (Or.inl h3)⟩
    refine hsA_mono hrest fun o2 h2 ↦ ?_
    rw [List.length_cons, rep_succ, layItems_append]
    simp only [layers6]
    exact runs_bind ho fun cl' hcl' ↦ h2 cl' hcl'

/-- **The 24 layers re-execute `layers6 κ (List.range 24)`** and hand on an `lt` claim. -/
theorem layers6G_runs (κ : ℕ) (hκ : 5 ≤ κ) (q : ℕ) (claim : ClaimC) (gate : Cell) (hg : gate.val M = 1)
    (hpt : claim.point.length = κ - 4) (cl : KClaim E2) (hrep : ClaimRep M claim cl) :
    HsA c M (layers6G κ q claim gate) fun o ↦
      Runs M (layItems (rep 24 (P18.layerTape κ)) q) (layers6 κ (List.range 24) cl)
        (fun cl' ↦ ClaimRep M o cl' ∧ o.point.length = κ - 4 ∧ LtS o.w) :=
  hsA_mono (laysG_runs κ hκ (List.range 24) q claim gate (fun _ hs ↦ List.mem_range.mp hs) hg hpt cl hrep)
    fun _ h ↦ runs_mono h fun _ ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3 (Or.inr (by simp))⟩

/-! ## Multi-segment (`D = 3, S = 8`, zero-RMFE, `κ + 3` eq rounds) layers -/

/-- The first position round of a zero-RMFE multi-segment layer (`κ + 3` eq rounds from `q`). -/
abbrev lCB (κ q : ℕ) : ℕ := layEnd (rep (κ + 3) (rnd 2 2)) q
/-- `t₀` of a multi-segment layer. -/
abbrev lDB (κ q : ℕ) : ℕ := layEnd (rep 11 (rnd 3 2)) (lCB κ q)
/-- The nonce lane of `β` in a multi-segment layer. -/
abbrev lEB (κ q : ℕ) : ℕ := layEnd [.E 3] (lDB κ q)

/-- **The multi-segment unpacked layer's tail on the stream** (`KB.layerTailB`). -/
theorem runs_layerTailB (M : Mem) (cl : KClaim E2) (pt' lpv : List E2) (fin : E2) (r : ℕ)
    (hB : dotF ((eqKernelF lpv).take LeanVM.Protocol.Verifier.keccakBits) cl.weights *
      (ev2 M (ld2 r) + (1 + ev2 M (ld2 (r + 2))) * ev2 M (ld2 (r + 4))) = fin) :
    Runs M (layItems [.E 3] r ++ layItems [.G 2] (layEnd [.E 3] r)) (Lvm6.KB.layerTailB cl pt' (lpv, fin))
      (fun cl' ↦ cl' = ⟨ev2 M (ld2 r) + ev2 M (ld2 (layEnd [.E 3] r + 1)) * (ev2 M (ld2 (r + 2)) +
        ev2 M (ld2 (layEnd [.E 3] r + 1)) * ev2 M (ld2 (r + 4))), [], pt',
        linearTransposeF (batchWF lpv (ev2 M (ld2 (layEnd [.E 3] r + 1))))⟩) := by
  have e : scal M r 3 = [ev2 M (ld2 r), ev2 M (ld2 (r + 2)), ev2 M (ld2 (r + 4))] := by
    simp [scal, List.range_succ]
  unfold Lvm6.KB.layerTailB
  refine runs_bind (runs_e2Reads' M 3 r) fun t ht ↦ ?_
  rw [ht, e]
  refine runs_bind' (l₁ := []) (List.nil_append _).symm (runs_require' hB) fun _ _ ↦ ?_
  refine runs_bind' (l₂ := []) (List.append_nil _).symm (runs_e2Sample' M (by norm_num) _)
    fun β hβ ↦ runs_pure ?_
  subst hβ
  rfl

/-- **The zero-RMFE multi-segment layer body** on a claim whose iota weights are `fs` and final-check
weight is `dotG`. -/
def layBodyMulti (κ step q : ℕ) (claim : ClaimC) (gate : Cell) (z one : C2) (fs : List C2)
    (dotG : List C2 → BM C2) : BM ClaimC :=
  let t0 := ld2 (lDB κ q)
  let t1 := ld2 (lDB κ q + 2)
  let t2 := ld2 (lDB κ q + 4)
  let β := ld2 (lEB κ q + 1)
  iotaMultiG z one κ step claim.point fs >>= fun iota ↦
  g2Add claim.value iota >>= fun v0 ↦
  eqRounds6 q v0 claim.point >>= fun vp ↦
  sc4 11 (lCB κ q) vp.1 >>= fun lc ↦
  dotG lc.1 >>= fun dot ↦
  g2One t1 >>= fun t1' ↦ g2Mul t1' t2 t0 >>= fun m ↦
  g2Mul dot m lc.2 >>= fun e2 ↦ g2Assert e2 gate >>= fun _ ↦
  g2Mul β t2 t1 >>= fun tt ↦ g2Mul β tt t0 >>= fun v' ↦
  pure ⟨v', [], vp.2, .lt lc.1 β⟩

/-- The multi-segment layer on the two kinds of carried weights. -/
def layWMulti (κ step q : ℕ) (claim : ClaimC) (gate : Cell) (z one : C2) : WRep → BM ClaimC
  | .first rl =>
    g2EqTab z [one] rl >>= fun B ↦ firstIotaG z B >>= fun fs ↦
      layBodyMulti κ step q claim gate z one fs (firstDotG z one B)
  | .lt pos β =>
    if pos.length = 11 then
      g2EqTab z [one] (pos.drop 6) >>= fun eL ↦ laneWG z β eL >>= fun B ↦
      g2EqTab z [one] (pos.take 6) >>= fun A ↦ ltIotaG z B A >>= fun fs ↦
        layBodyMulti κ step q claim gate z one fs (ltDotG z one B (pos.take 6))
    else failG claim one gate

/-- **The multi-segment layer gadget** (`G κ step q claim gate` of `LayerMultiHarStmt`). -/
def layer6MultiG (κ step q : ℕ) (claim : ClaimC) (gate : Cell) : BM ClaimC :=
  g2Zero (ld2 q) >>= fun z ↦ g2One z >>= fun one ↦ layWMulti κ step q claim gate z one claim.w

/-- The multi-segment layers `steps`, each `layEnd (KB.layerItemsB κ)` lanes after the last. -/
def laysMultiG (κ : ℕ) : List ℕ → ℕ → ClaimC → Cell → BM ClaimC
  | [], _, claim, _ => pure claim
  | step :: steps, q, claim, gate =>
    layer6MultiG κ step q claim gate >>= fun o ↦
      laysMultiG κ steps (layEnd (Lvm6.KB.layerItemsB κ) q) o gate

/-- **The 3 multi-segment layers** of a batch (steps `0, 1, 2`), lanes from `q`. -/
def layers6MultiG (κ q : ℕ) (claim : ClaimC) (gate : Cell) : BM ClaimC :=
  laysMultiG κ (List.range 3) q claim gate

end Lvm6.QK

end ScopeLvm6QKLay

section ScopeLvm6VPhiReg
-- New for lvm6 (WP-PHIV): the typed phase's region claims (`com`, `ks`, `σ`) in factored form. A region claim's
-- weight is `Σ_{y in the regions} eq(r, y)·eq(X, w(y))`, a plain sum over `2^19` (`com`), `2^18` (`ks`) or `2^11`
-- (`σ`) words per evaluation. When the map `w` is a shift on each region (`regAffB`, a start-up check) and the
-- region and its image are aligned, the sum is `eq(r_hi)·eq(X_hi)·Σ_{i<2^l} eq(r_lo, i)·eq(X_lo, i)`, the last
-- factor in closed form (`wPre`): about `3l` products.

/-!
# Factored region claims

* `regTermF`, `regSumF`: a region's weight in factored form (the plain sum when the alignment fails).
* `regAffB Ti s w`: on every region of source `s`, `w (base + i) = w base + i` (start-up, untimed).
* **`regSumF_eq`**: under `regAffB`, `regSumF = regSumW … (eq(r, y)·eq(X, w y))` at every point `X`.
* `regClaimFF`, `typedClaimsFX`, `fTypedProgEX`, `fTypedPhase6X`; **`tw_typedPhase6X`**: the typed phase's twin with the
  factored claims, under the three checks and any evaluator with `PhiOk`.
-/

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V Lvm.Typed Lvm.Loop
open LeanVM.Protocol.Compile hiding Proof Bytes Word

open Lvm6.Ty (TInst6 TyInst6 typedPhase6 regSumW)

/-- A region's weight `Σ_{i<2^l} eq(r, base + i)·eq(X, wb + i)`: factored when the region and its image are
aligned and the points long enough, else the plain sum (`w` the map). -/
def regTermF (r X : List FE2) (w : ℕ → ℕ) (reg : YReg) : FE2 :=
  let l := reg.log
  let wb := w reg.base
  if l ≤ r.length ∧ l ≤ X.length ∧ reg.base % 2 ^ l = 0 ∧ wb % 2 ^ l = 0 then
    eqAtF (r.drop l) (reg.base / 2 ^ l) * eqAtF (X.drop l) (wb / 2 ^ l) * (wPre (r.take l) (X.take l) (2 ^ l)).1
  else ((List.range (2 ^ l)).map fun i => eqAtF r (reg.base + i) * eqAtF X (w (reg.base + i))).sum

end Lvm6.V

end ScopeLvm6VPhiReg

section ScopeLvm6QKTree
-- New for lvm6 (WP CB). The two Keccak batches of the node circuit assembled from their parts:
-- CB-1 (the tree batch, FORMAT6 §6.2 rows 1–10) and CB-2 (the sponge caller and its core, §6.3),
-- each the head, the 12 layers, the middle-state opening and the input end, in stream order.

/-!
# CB-1 and CB-2 (assembly)

* **`treeG6 κ a gate`**: `treeHeadG`, then `layers6G` on the first claim (`claim0`: value and `μ`
  from the head, point `(u :: ρ).drop 4 ++ [r_seg]`, weights `first r_lane`), then `treeMidG`
  (slots `8 + ℓ`), then the input end `treeEndG`; lanes from `a`, each part at the `layEnd` of the
  items before it (`treeItems_split`). **`treeHar : TreeHarStmt treeG6`**.
* **`spG6 h a gate`**: the same on the sponge head (`spHeadG`; slots `25 + ℓ`, end `spEndG`).
  **`spHar : SpHarStmt spG6`**.

The programs are regrouped (`treeRest_eq`, `spRest_eq`) so that the middle-state opening is
`midProg` and the layers run at `κ` (not `κ − 4 + 4`).
-/

set_option autoImplicit false

namespace Lvm6.QK

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr (Shape)
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.K Lvm6.KPack
open Lvm6 (Item rep rnd)

variable {c : Ctx} {M : Mem}

/-! ## Combinators -/

/-- Two postconditions of one run (the program is deterministic). -/
theorem runs_and {β : Type} {lay : List LEv} {p : VerifierProgram β} {P Q : β → Prop}
    (hP : Runs M lay p P) (hQ : Runs M lay p Q) : Runs M lay p fun b ↦ P b ∧ Q b := fun hp evs he ↦ by
  obtain ⟨o1, h1, hP1⟩ := hP hp evs he
  obtain ⟨o2, h2, hQ2⟩ := hQ hp evs he
  rw [h1] at h2
  cases h2
  exact ⟨o1, h1, hP1, hQ2⟩

/-- A family of gadget facts, one for each hypothesis-satisfying index. -/
theorem hsA_forall {α ι : Type} {g : BM α} {R : ι → Prop} {Q : ι → α → Prop}
    (h : ∀ i, R i → HsA c M g (Q i)) : HsA c M g fun o ↦ ∀ i, R i → Q i o :=
  fun p hh ha i hi ↦ h i hi p hh ha

/-! ## CB-1: the zero-midstate `16:1` RMFE tree batch (`D = 24, S = 1`, `Shape.tape`) -/

/-- The items of the tree batch, part by part (zero-midstate `16:1` RMFE `D = 24, S = 1`). -/
theorem treeItems_split (κ : ℕ) :
    treeItems κ = headItems κ ++ (rep 24 (P18.layerTape κ) ++ treeEndItems) := by
  simp only [treeItems, Shape.treePart, ↓reduceIte, Shape.keccakCoreTape, headItems,
    treeEndItems, List.cons_append, List.nil_append, List.append_assoc,
    show κ - 1 - 1 = κ - 2 by omega]
  rfl

/-- The first claim's cells (`16:1` RMFE `Shape.tape`: value & `μ` from head, point `inst.drop 4`, weights `first rlane`). -/
def claim0 (value : C2) (mu inst rlane : List C2) : ClaimC := ⟨value, mu, inst.drop 4, .first rlane⟩

theorem claim0_rep (value : C2) (mu inst rlane : List C2) (out : List E2)
    (hmu : mu.map (ev2 M) = (firstClaimT (inst.map (ev2 M)) (rlane.map (ev2 M)) out).mu)
    (hv : ev2 M value = (firstClaimT (inst.map (ev2 M)) (rlane.map (ev2 M)) out).value) :
    ClaimRep M (claim0 value mu inst rlane)
      (firstClaimT (inst.map (ev2 M)) (rlane.map (ev2 M)) out) := by
  simp only [ClaimRep, claim0, wOf, List.map_drop]
  exact ⟨hv, hmu, rfl, by rw [firstClaimT]⟩

/-- **The zero-midstate `16:1` RMFE tree batch gadget** for `2^κ` rows, lanes from `a`. -/
def treeG6 (κ a : ℕ) (gate : Cell) : BM TreeOutC :=
  let q1 := layEnd (headItems κ) a
  let q2 := layEnd (rep 24 (P18.layerTape κ)) q1
  treeHeadG κ a >>= fun hd ↦
  layers6G κ q1 (claim0 hd.value hd.mu (hd.u :: hd.ρ) hd.rlane) gate >>= fun cl ↦
  En.treeEndG κ q2 cl gate >>= fun en ↦
  pure ⟨hd.δ, hd.ρ, hd.dd, hd.u, en.2.1, en.2.2⟩

/-- **CB-1: the tree batch gadget re-executes `treeProg κ`.** -/
theorem treeHar : TreeHarStmt treeG6 := by
  refine fun κ hκ a gate ↦ (har_iff _ _ _ _ _).2 fun c M hg ↦ ?_
  rw [treeItems_split κ, layItems_append, layItems_append, treeProg_head]
  unfold treeG6
  refine hsA_bind (hsA_of_hs (treeHead_runs (c := c) (M := M) κ a)) fun hd hhd ↦ ?_
  refine hsA_mono (hsA_forall (R := fun v ↦ HeadRep M hd v ∧ v = headVals M κ a) fun v hv ↦ ?_)
    fun o h ↦ runs_bind (runs_and hhd (runs_treeHead M κ a)) h
  obtain ⟨⟨hδ, hρ, hdd, hu, ho, hrl, hlan, hmu, hval⟩, hvv⟩ := hv
  have hρl : v.2.1.length = κ - 1 := by rw [hvv]; simp [headVals, draws]; omega
  have hrep0 := claim0_rep (M := M) hd.value hd.mu (hd.u :: hd.ρ) hd.rlane
    (oLow v.2.2.2.1 v.2.2.1 ++ v.2.2.2.2.1)
    (by rw [hmu, List.map_cons, hu, hρ, hrl]) (by rw [hval, List.map_cons, hu, hρ, hrl])
  rw [List.map_cons, hu, hρ, hrl] at hrep0
  have hpt0 : (claim0 hd.value hd.mu (hd.u :: hd.ρ) hd.rlane).point.length = κ - 4 := by
    have h1 := congrArg List.length hρ
    simp only [List.length_map] at h1
    simp only [claim0, List.length_drop, List.length_cons]
    omega
  unfold treeRest
  refine hsA_bind (layers6G_runs κ hκ _ _ gate hg hpt0 _ hrep0) fun cl hcl ↦ ?_
  refine hsA_bind (hsA_forall (R := fun cl' ↦ ClaimRep M cl cl' ∧ cl.point.length = κ - 4 ∧ LtS cl.w)
    fun cl' h ↦ En.treeEnd_har κ hκ _ cl gate c M hg h.2.1 h.2.2 cl' h.1) fun en hen ↦ hsA_pure ?_
  refine runs_bind hcl fun cl' hcl' ↦
    runs_bind' (List.append_nil _).symm (hen cl' hcl') fun e he ↦ runs_pure ?_
  exact ⟨hδ, hρ, hdd, hu, he.2.1, he.2.2⟩

/-! ## CB-2 multi-segment (`D = 3, S = 8`, zero-RMFE): the sponge caller and its core -/

/-- The first claim's cells for zero-RMFE multi-segment (`3` segment bits, `5` lane bits). -/
def claim0Multi (value : C2) (mu inst sl : List C2) : ClaimC :=
  ⟨value, mu, inst ++ sl.take 3, .first (sl.drop 3)⟩

/-- **The multi-segment sponge caller gadget** for `2^h` rows, lanes from `a`. -/
def spG6Multi (h a : ℕ) (gate : Cell) : BM SpOutC :=
  let q1 := layEnd (spHeadItemsMulti h) a
  let q2 := layEnd (rep 3 (Lvm6.KB.layerItemsB h)) q1
  spHeadGMulti h a >>= fun hd ↦
  layers6MultiG h q1 (claim0Multi hd.value hd.mu hd.r hd.sl) gate >>= fun cl ↦
  spMidGMulti q2 hd.cst (hd.sl.take 3) hd.lanes gate >>= fun om ↦
  En.spEndMultiG h (layEnd midItemsMulti q2) cl gate >>= fun en ↦
  pure ⟨hd.r, hd.v, om.1, om.2, en.2.1, en.2.2⟩

end Lvm6.QK

end ScopeLvm6QKTree

section ScopeLvm6QCFinE
-- New for lvm6 (WP CC8). The deployed final level's gadgets for CC-8: the row fold `fvE` by CCV's
-- value gadget with no high part (`valsGen … []`), the final polynomial `fpolyE` at the positions'
-- points (`fpGen`, from CCV's `W_i`/`Ŵ_i`/`X_s` chain), CC-3a's positions, and CC-8 at W1's
-- deployed final level (`finE2`, `fvE`, `chkE`) with only the weight cell left as a hypothesis.

/-!
# The deployed final level (CC-8 at `finE2`)

* `highF_nil`, `fvE_eq_valsE`, `fvGen`, **`fvGen_ok`**: `ValsAt` for `fvE` (CCV's `valsEHar` at `hi = []`).
* `fpV`, `eval_fpolyE`: `fpolyE κ ℓ s` at `K(p)` is `Σ_{j<2^κ} s_j X_j(a) + Ŵ_κ(a)·Σ_{j<ℓ} s_{2^κ+j} X_j(a)`.
* `fpPre` (the class prelude: zero, one, constants `W_i(e_i)^{±1}` for `i < fpN`), `fpAt` (one
  instance per position, no constant inside), `fpGen`, **`fpGen_ok : FpAt (finE2 …) (fpGen κ ℓ)`**.
* **`finHarE`**: CC-8 at `finE2 κ ℓ h kq t c` with `posGen B`, `fvGen`, `fpGen`: for any weight
  gadget meeting `WAt Pre w`, `finGen` re-executes `finP … (fvE false h ℓ hh) (chkE gT κ) w σ`.
-/

set_option autoImplicit false

namespace Lvm6.QC

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK

variable {c : Ctx} {M : Mem}

/-! ## The row fold -/

theorem highF_nil (κ ℓ : ℕ) : Whir.highF κ ℓ [] = 0 := by
  simp [Whir.highF]

theorem fvE_eq_valsE (z : Bool) (h ℓ κ : ℕ) (hh : h ≤ 64) {t : ℕ} (rs : List (Whir.Rnd E2)) :
    Whir.fvE z h ℓ hh (t := t) rs = Whir.valsE z h ℓ κ hh rs [] := by
  funext ps rows k
  simp [Whir.fvE, Whir.valsE, highF_nil]

/-- **The final level's row fold**: CCV's value gadget with no high part. -/
def fvGen (h ℓ κ : ℕ) (rc : List RndC) (ps : List Cell) (rows : List (List (Option ℕ)))
    (gate : Cell) : BM (List C2) :=
  valsGen false h ℓ κ rc [] ps rows gate

theorem fvGen_ok (h ℓ κ : ℕ) (hh : h ≤ 64) {t : ℕ} : ∀ (c : Ctx) (M : Mem) (rc : List RndC)
    (rs : List (Whir.Rnd E2)), RndsRep M rc rs →
      ValsAt (t := t) c M (fun _ ↦ Whir.fvE false h ℓ hh rs) (fun _ ↦ fvGen h ℓ κ rc) := by
  intro c M rc rs hr hi ps rows gate hg
  refine hsA_mono (valsEHar false h ℓ κ hh t c M rc rs hr [] ps rows gate hg) fun cs hcs p hp ↦ ?_
  rw [hcs p hp, fvE_eq_valsE false h ℓ κ hh rs]
  rfl

/-! ## The final polynomial at a point -/

/-- The value of `fpolyE κ ℓ s` at `a`. -/
noncomputable def fpV (κ ℓ : ℕ) (s : List E2) (a : K) : E2 :=
  ((List.range (2 ^ κ)).map fun j ↦ s.getD j 0 * algebraMap K E2 (novelAt j a)).sum +
    algebraMap K E2 (normVanishingAt κ a) *
      ((List.range ℓ).map fun j ↦ s.getD (2 ^ κ + j) 0 * algebraMap K E2 (novelAt j a)).sum

theorem eval_novelF (j : ℕ) (a : K) :
    (Whir.novelF (F := E2) j).eval (algebraMap K E2 a) = algebraMap K E2 (novelAt j a) := by
  show ((novel j).map (algebraMap K E2)).eval _ = _
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, eval_novel]

theorem eval_fpolyE (κ ℓ : ℕ) (s : List E2) (a : K) :
    (Whir.fpolyE κ ℓ s Whir.lane0).eval (algebraMap K E2 a) = fpV κ ℓ s a := by
  have hm : (Whir.msgPolyF κ (fun u ↦ s.getD (bitsToNat u) 0)).eval (algebraMap K E2 a) =
      ((List.range (2 ^ κ)).map fun j ↦ s.getD j 0 * algebraMap K E2 (novelAt j a)).sum := by
    simp only [Whir.msgPolyF, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.eval_finsetSum,
      Polynomial.eval_smul, smul_eq_mul]
    rw [← sum_range_list, ← Fin.sum_univ_eq_sum_range, ← (bitsEquiv κ).sum_comp]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [bitsEquiv_val, eval_novelF]
  have hd : ∀ j, (s.drop (2 ^ κ)).getD j 0 = s.getD (2 ^ κ + j) 0 := fun j ↦ by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  show (Whir.msgPolyF κ (fun u ↦ s.getD (bitsToNat u) 0) + Whir.highF κ ℓ (s.drop (2 ^ κ))).eval
    (algebraMap K E2 a) = _
  rw [Polynomial.eval_add, eval_highF, hm, fpV]
  simp only [hd]

end Lvm6.QC

end ScopeLvm6QCFinE

section ScopeLvm6NodeQ
-- New for lvm6 (WP NODE). The node circuit's generator in `prog6`'s order: the families that read only the
-- child's stream lanes and the node's `PUB` lanes (CB's tree, sponge caller and link, CD's typed phases),
-- placed at their stream lanes, and the composed HAR. CA's `Q_link`/`Q_sig`, the PoW rows and CC's opening
-- gadgets are marked slots (below).

/-!
# The node circuit's generator (`node6E`) and its HAR (`node6E_har`)

**Lanes.** A part of `sched6 P17` that follows the items `pre` starts in the buffer of chain entry
`2 + queriesOf pre` (entries 0 and 1 are `q₀` and the seed), whose query starts at stream word
`eLane6 P6 i + 1`, its buffer at `eLane6 P6 i + 5` (length word and the previous answer), after the lanes
still pending from `pre` (`pendL`: `E k` 2k lanes, `K k` k lanes, a cap `4·2^lv` lanes; a draw flushes).
`partLane pre` is that lane. Within a part without caps or openings the items are contiguous (`layEnd`).

**Order** (`prog6`: commit, tree, sponge, typed, ring, opening):
1. commit (`CAP(0)`, `B`, `G D`, `E(1)`): lanes only, no rows.
2. tree `treeG6 18` at `aTree`; 3. sponge caller `spG6 13` at `aSp`, link `ksLinkG6 13 10 3390 7567 8032` at
   `aLink = layEnd (spItems 13) aSp`; 4. typed `ty6` at `aTy`.
5. ring (`ringGen`), opening rounds (`roundsGen`): CC's transcript gadgets place no rows.
- **SLOT `qlink6`/`qsig6`/`sigLeafCopy6`** (CA, CD): need the `K` input regions `QLT` (`CONST`), the `BITS`
  outputs (aux rows) and the `KS` aliases of the node's own sponge rows (`I.xs`, `I.ys`, `I.md`); not placed yet.
- **SLOT PoW rows** (`PowLay` of every family: one range check per ground draw, season 1's `powBlk`).
- **SLOT CC `posG`/`valsG`/final level/claim batch** (W1's deployed `TailIface`; CC-8).
The gate is the node flag `b` (`PUB` lane 1).
-/

set_option autoImplicit false

namespace Lvm6.Node

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V
open Lvm6.Q (eLane6)
open Lvm6.QK
open Lvm6.QD
open Lvm6.Ty (TInst6 typedProgE typedClaimsE phiVarsE PhiQE)
open Lvm6.K (treeProg)
open Lvm6.KB (spCaller6Multi spItemsB)

/-! ## Lanes -/

/-- The lanes still pending in the buffer after the items (`E k`: `2k`, `K k`: `k`, a cap: `4·2^lv`; any draw
flushes). -/
def pendL (L : List V.Lev) : List V.Item → ℕ → ℕ
  | [], n => n
  | .E k :: r, n => pendL L r (n + 2 * k)
  | .K k :: r, n => pendL L r (n + k)
  | .cap i :: r, n => pendL L r (n + 4 * 2 ^ (L.getD i default).lv)
  | _ :: r, _ => pendL L r 0

/-- **The stream lane of the first item of the part after `pre`** (in `sched6 P17`). -/
def partLane (pre : List V.Item) : ℕ :=
  eLane6 P6 (2 + V.queriesOf P17.levs pre) + 5 + pendL P17.levs pre 0

/-- The tree part's first lane. -/
def aTree : ℕ := partLane P17.commitPart

/-- The sponge caller's first lane. -/
def aSp : ℕ := partLane (P17.commitPart ++ P17.treePart)

/-- The sponge link's first lane (contiguous after the caller and the core). -/
def aLink : ℕ := layEnd (spItemsB 12) aSp

/-- The typed phases' first lane (CD's `aTy`). -/
def aTy : ℕ := partLane (P17.commitPart ++ P17.treePart ++ P17.spongePart)

/-! ## The generator -/

/-- What the composed families hand on. -/
structure NodeOutE where
  tree : TreeOutC
  sp : SpOutC
  link : LinkOutC
  ty : TyOutC

/-- **The node circuit's stream families** in `prog6`'s order (slots: module doc). -/
def node6E (Ti : TInst6) (pubC : ℕ → Cell) (ain : List C2) (yIn : C2) (own : List C2) (ownY : C2)
    (gate : Cell) : BM NodeOutE :=
  treeG6 18 aTree gate >>= fun t ↦ spG6Multi 12 aSp gate >>= fun s ↦
    ksLinkG6 12 10 2954 3471 3936 aLink gate >>= fun l ↦
      ty6 Ti pubC ain yIn own ownY aTy gate >>= fun y ↦ pure ⟨t, s, l, y⟩

/-! ## The composed HAR -/

variable {c : Ctx} {M : Mem}

end Lvm6.Node

end ScopeLvm6NodeQ

section ScopeTerminalPolynomial

namespace Lvm6.QC

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK

variable {c : Ctx} {M : Mem}

theorem hs_novG_bounded {z one : C2} (hz : ev2 M z = 0) (hone : ev2 M one = 1) (a : K) {n : ℕ}
    (nws : List C2) (hn : ∀ i < n, ev2 M (nws.getD i z) = algebraMap K E2 (normVanishingAt i a))
    (s : ℕ) (hs : s < 2 ^ n) :
    Hs c M (novG z one nws s) fun r ↦ ev2 M r = algebraMap K E2 (novelAt s a) :=
  hs_mono (hs2_prod hz one _) fun r hr ↦ by
    have e : ∀ i ∈ (List.range 64).filter (fun i ↦ s.testBit i),
        (ev2 M ∘ fun i ↦ nws.getD i z) i = algebraMap K E2 (normVanishingAt i a) := fun i hi ↦ by
      have hb : s.testBit i = true := (List.mem_filter.mp hi).2
      have hbit := Nat.ge_two_pow_of_testBit hb
      have hi' : i < n := by
        by_contra! hni
        have hp : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hni
        exact (not_lt_of_ge (hp.trans hbit)) hs
      exact hn i hi'
    rw [hr, hone, one_mul, List.map_map, List.map_congr_left e, ← prod_map_ite_filter,
      ← prod_range_list, novelAt, map_prod]
    exact Finset.prod_congr rfl fun i _ ↦ by by_cases hb : s.testBit i <;> simp [hb]

end Lvm6.QC

end ScopeTerminalPolynomial
