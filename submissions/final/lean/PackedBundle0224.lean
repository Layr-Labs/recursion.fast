import PackedBundle0216
import Lvm6VPhiR3
import SmallCapsSites
import MultiproofCanonical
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

/-- **CB-L: the frozen one-layer statement holds of `layer6G`.** -/
theorem layer6G_har : LayerHarStmt layer6G :=
  fun κ hκ step hstep q claim gate _ _ hg hpt cl hrep ↦
    hsA_mono (layer6G_har' κ hκ step hstep q claim gate hg hpt cl hrep) fun _ h ↦
      runs_mono h fun _ ⟨h1, h2, pos, β, h3, _⟩ ↦ ⟨h1, h2, pos, β, h3⟩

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

/-- **`KB.layer6Multi` on the stream** (zero-RMFE), from the final check and the two sumchecks' runs. -/
theorem runs_layer6Multi (M : Mem) (κ step q : ℕ) (cl : KClaim E2)
    (v1 : E2) (pt' : List E2)
    (hpack : Runs M (layItems (rep (κ + 3) (rnd 2 2)) q)
      (packRoundsN gC3 cl.point (cl.value + Lvm6.KB.iotaSB κ step cl))
      (fun res ↦ res.1 = v1 ∧ res.2 = pt'))
    (lpv : List E2) (fin : E2)
    (hsc : Runs M (layItems (rep 11 (rnd 3 2)) (lCB κ q)) (sumcheckE2 gC3 v1 4 (List.replicate 11 none))
      (fun res ↦ res.1 = lpv ∧ res.2 = fin))
    (hB : dotF ((eqKernelF lpv).take LeanVM.Protocol.Verifier.keccakBits) cl.weights *
      (ev2 M (ld2 (lDB κ q)) + (1 + ev2 M (ld2 (lDB κ q + 2))) * ev2 M (ld2 (lDB κ q + 4))) = fin) :
    Runs M (layItems (Lvm6.KB.layerItemsB κ) q) (Lvm6.KB.layer6Multi κ step cl) (fun cl' ↦ cl' =
      ⟨ev2 M (ld2 (lDB κ q)) + ev2 M (ld2 (lEB κ q + 1)) * (ev2 M (ld2 (lDB κ q + 2)) +
        ev2 M (ld2 (lEB κ q + 1)) * ev2 M (ld2 (lDB κ q + 4))), [],
        pt', linearTransposeF (batchWF lpv (ev2 M (ld2 (lEB κ q + 1))))⟩) := by
  rw [Lvm6.KB.layerItemsB_eq]
  simp only [layItems_append]
  unfold Lvm6.KB.layer6Multi
  refine runs_bind hpack fun vp hvp ↦ ?_
  rw [hvp.1, hvp.2]
  refine runs_bind hsc fun lv hlv ↦ ?_
  obtain rfl : lv = (lpv, fin) := Prod.ext hlv.1 hlv.2
  exact runs_layerTailB M cl pt' lpv fin (lDB κ q) hB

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

/-- **The multi-segment layer body re-executes `KB.layer6Multi`**, final check included. -/
theorem layBodyMulti_har (κ : ℕ) (step : ℕ) (hstep : step < 3) (q : ℕ) (claim : ClaimC)
    (gate : Cell) (hg : gate.val M = 1) (hpt : claim.point.length = κ + 3) (cl : KClaim E2)
    (hrep : ClaimRep M claim cl) {z one : C2} (hz : z.val M = 0) (hone : one.val M = 1) (fs : List C2)
    (hfs : fs.map (ev2 M) = (List.range 7).map fun i ↦ cl.weights.getD (iotaPos i) 0)
    (dotG : List C2 → BM C2)
    (hdot : ∀ lp : List C2, lp.length = 11 → Hs c M (dotG lp) fun d ↦
      ev2 M d = dotF ((eqKernelF (lp.map (ev2 M))).take LeanVM.Protocol.Verifier.keccakBits) cl.weights) :
    HsA c M (layBodyMulti κ step q claim gate z one fs dotG) fun o ↦
      Runs M (layItems (Lvm6.KB.layerItemsB κ) q) (Lvm6.KB.layer6Multi κ step cl)
        (fun cl' ↦ ClaimRep M o cl' ∧ o.point.length = κ + 3 ∧ LtS o.w) := by
  obtain ⟨hv, -, hpt', -⟩ := hrep
  unfold layBodyMulti
  refine hsA_bind (hsA_of_hs (hs_iotaMultiG hz hone κ step hstep claim.point fs cl hpt' hfs))
    fun iota hiota ↦ ?_
  refine hsA_bind (hsA_of_hs (hs2_add _ _)) fun v0 hv0 ↦ ?_
  have hv0' : ev2 M v0 = cl.value + Lvm6.KB.iotaSB κ step cl := by
    rw [hv0, hv, hiota]
  refine hsA_bind (hsA_of_hs (hs_and (eqRounds6_runs (c := c) gC3 (by norm_num) q v0 claim.point)
    (hs_eqRounds6_len _ _ _))) fun vp ⟨hvp, hvpl⟩ ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_and (sc4_runs (c := c) gC3 (by norm_num) 11 (lCB κ q) vp.1)
    (hs_sc4_len _ _ _))) fun lc ⟨hlc, hlcl⟩ ↦ ?_
  refine hsA_bind (hsA_of_hs (hdot lc.1 hlcl)) fun dot hdt ↦ ?_
  refine hsA_bind (hsA_of_hs (hs2_one _)) fun t1' ht1' ↦
    hsA_bind (hsA_of_hs (hs2_mul _ _ _)) fun m hm ↦ hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun e2 he2 ↦
    hsA_bind (hsA_g2Assert e2 gate hg) fun _ hE2 ↦ hsA_bind (hsA_of_hs (hs2_mul _ _ _)) fun tt htt ↦
    hsA_bind (hsA_of_hs (hs2_mul _ _ _)) fun v' hv' ↦ hsA_pure ?_
  have hB : dotF ((eqKernelF (lc.1.map (ev2 M))).take LeanVM.Protocol.Verifier.keccakBits) cl.weights *
      (ev2 M (ld2 (lDB κ q)) + (1 + ev2 M (ld2 (lDB κ q + 2))) * ev2 M (ld2 (lDB κ q + 4))) = ev2 M lc.2 := by
    have h0 : dot.val M * m.val M = lc.2.val M := by
      rw [he2] at hE2
      linear_combination hE2 - lc.2.val M * CharTwo.two_eq_zero (R := FE2)
    have h1 : ev2 M dot * ev2 M m = ev2 M lc.2 := by simp only [ev2, ← FE2.fe2_mul_eq, h0]
    rw [← h1, hdt, hm, ht1']
    ring
  rw [hpt, hpt', hv0'] at hvp
  refine runs_mono (runs_layer6Multi M κ step q cl _ _ hvp _ _ hlc hB) fun cl' hcl' ↦ ?_
  subst hcl'
  refine ⟨⟨?_, rfl, rfl, rfl⟩, by show vp.2.length = κ + 3; rw [hvpl, hpt], lc.1, _, rfl, hlcl⟩
  show ev2 M v' = ev2 M (ld2 (lDB κ q)) + ev2 M (ld2 (lEB κ q + 1)) *
    (ev2 M (ld2 (lDB κ q + 2)) + ev2 M (ld2 (lEB κ q + 1)) * ev2 M (ld2 (lDB κ q + 4)))
  rw [hv', htt]
  ring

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

theorem layer6MultiG_har' (κ : ℕ) (_hκ : 5 ≤ κ) (step : ℕ) (hstep : step < 3) (q : ℕ) (claim : ClaimC)
    (gate : Cell) (hg : gate.val M = 1) (hpt : claim.point.length = κ + 3) (cl : KClaim E2)
    (hrep : ClaimRep M claim cl) :
    HsA c M (layer6MultiG κ step q claim gate) fun o ↦
      Runs M (layItems (Lvm6.KB.layerItemsB κ) q) (Lvm6.KB.layer6Multi κ step cl)
        (fun cl' ↦ ClaimRep M o cl' ∧ o.point.length = κ + 3 ∧ LtS o.w) := by
  unfold layer6MultiG
  refine hsA_bind (hsA_of_hs (hs_g2Zero _)) fun z hz ↦ hsA_bind (hsA_of_hs (hs_g2One z)) fun one hone ↦ ?_
  rw [hz, add_zero] at hone
  have hw := hrep.2.2.2
  cases hcw : claim.w with
  | first rl =>
    simp only [hcw, wOf] at hw
    simp only [layWMulti]
    refine hsA_bind (hsA_of_hs (hs_tab hz hone rl)) fun B hB ↦
      hsA_bind (hsA_of_hs (hs_firstIotaG hz B _ hB)) fun fs hfs ↦ ?_
    refine layBodyMulti_har κ step hstep q claim gate hg hpt cl hrep hz hone fs ?_ _ fun lp hlp ↦
      hs_mono (hs_firstDotG hz hone B _ hB lp hlp) fun d hd ↦ ?_
    · rw [hfs, ← hw, firstW_eq]
    · rw [hd, ← hw, firstW_eq]
  | lt pos β =>
    simp only [hcw, wOf] at hw
    simp only [layWMulti]
    split_ifs with hl
    · have hW : cl.weights = linearTransposeF (Lvm.Q1.prodWG (Lvm.Q1.eqAtG ((pos.map (ev2 M)).take 6))
          (laneWB (pos.map (ev2 M)) (ev2 M β))) := by
        rw [← hw, batchW_eq (p := pos.map (ev2 M)) (by simp [hl])]
      refine hsA_bind (hsA_of_hs (hs_tab hz hone _)) fun eL heL ↦
        hsA_bind (hsA_of_hs (hs_laneWG hz β pos eL heL)) fun B hB ↦
        hsA_bind (hsA_of_hs (hs_tab hz hone _)) fun A hA ↦
        hsA_bind (hsA_of_hs (hs_ltIotaG hz B _ hB A _ hA)) fun fs hfs ↦ ?_
      refine layBodyMulti_har κ step hstep q claim gate hg hpt cl hrep hz hone fs ?_ _ fun lp hlp ↦
        hs_mono (hs_ltDotG hz hone B _ hB (pos.take 6) (by simp [hl]) lp hlp) fun d hd ↦ ?_
      · rw [hfs, hW, List.map_take]
      · rw [hd, hW, List.map_take]
    · exact hsA_failG hone hg

theorem layer6MultiG_har : LayerMultiHarStmt layer6MultiG :=
  fun κ hκ step hstep q claim gate _ _ hg hpt cl hrep ↦
    hsA_mono (layer6MultiG_har' κ hκ step hstep q claim gate hg hpt cl hrep) fun _ h ↦
      runs_mono h fun _ ⟨h1, h2, pos, β, h3, _⟩ ↦ ⟨h1, h2, pos, β, h3⟩

/-- The multi-segment layers `steps`, each `layEnd (KB.layerItemsB κ)` lanes after the last. -/
def laysMultiG (κ : ℕ) : List ℕ → ℕ → ClaimC → Cell → BM ClaimC
  | [], _, claim, _ => pure claim
  | step :: steps, q, claim, gate =>
    layer6MultiG κ step q claim gate >>= fun o ↦
      laysMultiG κ steps (layEnd (Lvm6.KB.layerItemsB κ) q) o gate

/-- **The 3 multi-segment layers** of a batch (steps `0, 1, 2`), lanes from `q`. -/
def layers6MultiG (κ q : ℕ) (claim : ClaimC) (gate : Cell) : BM ClaimC :=
  laysMultiG κ (List.range 3) q claim gate

theorem laysMultiG_runs (κ : ℕ) (hκ : 5 ≤ κ) : ∀ (steps : List ℕ) (q : ℕ) (claim : ClaimC) (gate : Cell),
    (∀ s ∈ steps, s < 3) → gate.val M = 1 → claim.point.length = κ + 3 →
      ∀ cl : KClaim E2, ClaimRep M claim cl →
        HsA c M (laysMultiG κ steps q claim gate) fun o ↦
          Runs M (layItems (rep steps.length (Lvm6.KB.layerItemsB κ)) q)
            (Lvm6.KB.layers6Multi κ steps cl)
            (fun cl' ↦ ClaimRep M o cl' ∧ o.point.length = κ + 3 ∧ (LtS claim.w ∨ steps ≠ [] → LtS o.w))
  | [], _, _, _, _, _, hpt, _, hrep =>
    hsA_pure (runs_pure ⟨hrep, hpt, fun h ↦ h.elim id fun h' ↦ absurd rfl h'⟩)
  | step :: steps, q, claim, gate, hs, hg, hpt, cl, hrep => by
    simp only [laysMultiG]
    refine hsA_bind (layer6MultiG_har' κ hκ step (hs step (by simp)) q claim gate hg hpt cl hrep)
      fun o ho ↦ ?_
    have hrest : HsA c M (laysMultiG κ steps (layEnd (Lvm6.KB.layerItemsB κ) q) o gate) fun o2 ↦
        ∀ cl', (ClaimRep M o cl' ∧ o.point.length = κ + 3 ∧ LtS o.w) →
          Runs M (layItems (rep steps.length (Lvm6.KB.layerItemsB κ)) (layEnd (Lvm6.KB.layerItemsB κ) q))
            (Lvm6.KB.layers6Multi κ steps cl')
            (fun cl'' ↦ ClaimRep M o2 cl'' ∧ o2.point.length = κ + 3 ∧
              (LtS claim.w ∨ step :: steps ≠ [] → LtS o2.w)) := by
      intro p hh ha cl' ⟨h1, h2, h3⟩
      exact runs_mono (laysMultiG_runs κ hκ steps _ o gate (fun s hs' ↦ hs s (List.mem_cons_of_mem _ hs'))
        hg h2 cl' h1 p hh ha) fun _ ⟨r1, r2, r3⟩ ↦ ⟨r1, r2, fun _ ↦ r3 (Or.inl h3)⟩
    refine hsA_mono hrest fun o2 h2 ↦ ?_
    rw [List.length_cons, rep_succ, layItems_append]
    simp only [Lvm6.KB.layers6Multi]
    exact runs_bind ho fun cl' hcl' ↦ h2 cl' hcl'

/-- **The 3 multi-segment layers re-execute `KB.layers6Multi κ (List.range 3)`** and hand on an `lt` claim. -/
theorem layers6MultiG_runs (κ : ℕ) (hκ : 5 ≤ κ) (q : ℕ) (claim : ClaimC) (gate : Cell) (hg : gate.val M = 1)
    (hpt : claim.point.length = κ + 3) (cl : KClaim E2) (hrep : ClaimRep M claim cl) :
    HsA c M (layers6MultiG κ q claim gate) fun o ↦
      Runs M (layItems (rep 3 (Lvm6.KB.layerItemsB κ)) q)
        (Lvm6.KB.layers6Multi κ (List.range 3) cl)
        (fun cl' ↦ ClaimRep M o cl' ∧ o.point.length = κ + 3 ∧ LtS o.w) :=
  hsA_mono (laysMultiG_runs κ hκ (List.range 3) q claim gate (fun _ hs ↦ List.mem_range.mp hs) hg hpt cl hrep)
    fun _ h ↦ runs_mono h fun _ ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3 (Or.inr (by simp))⟩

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

/-- **The factored region weight** of source `s`. -/
def regSumF (Ti : TInst6) (s : YSrc) (w : ℕ → ℕ) (r X : List FE2) : FE2 :=
  (Ti.lay.yregs.map fun reg => if (reg.src == s) = true then regTermF r X w reg else 0).sum

/-- **The start-up check**: `w` is a shift on every region of source `s`. -/
def regAffB (Ti : TInst6) (s : YSrc) (w : ℕ → ℕ) : Bool :=
  Ti.lay.yregs.all fun reg => reg.src != s || (List.range (2 ^ reg.log)).all fun i => w (reg.base + i) == w reg.base + i

theorem regTermF_eq (r X : List FE2) (w : ℕ → ℕ) (reg : YReg)
    (hw : ∀ i < 2 ^ reg.log, w (reg.base + i) = w reg.base + i) :
    regTermF r X w reg = ((List.range (2 ^ reg.log)).map fun i => eqAtF r (reg.base + i) * eqAtF X (w (reg.base + i))).sum := by
  unfold regTermF
  simp only
  split
  · rename_i h
    obtain ⟨hr, hX, hb, hwb⟩ := h
    obtain ⟨q, hq⟩ : 2 ^ reg.log ∣ reg.base := Nat.dvd_of_mod_eq_zero hb
    obtain ⟨q', hq'⟩ : 2 ^ reg.log ∣ w reg.base := Nat.dvd_of_mod_eq_zero hwb
    have hl1 : (r.take reg.log).length = reg.log := by simp [hr]
    have hl2 : (X.take reg.log).length = reg.log := by simp [hX]
    rw [wPre_eq _ _ _ (by rw [hl1, hl2]) (by rw [hl1])]
    simp only
    rw [← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun i hi => ?_)
    have hi' : i < 2 ^ reg.log := List.mem_range.mp hi
    rw [hw i hi', hq', hq, show 2 ^ reg.log * q + i = i + 2 ^ reg.log * q by ring,
      show 2 ^ reg.log * q' + i = i + 2 ^ reg.log * q' by ring, eq_split r _ _ _ hr hi', eq_split X _ _ _ hX hi',
      Nat.mul_div_cancel_left _ (by positivity), Nat.mul_div_cancel_left _ (by positivity)]
    ring
  · rfl

theorem regSumF_eq (Ti : TInst6) (s : YSrc) (w : ℕ → ℕ) (h : regAffB Ti s w = true) (r X : List FE2) :
    regSumF Ti s w r X = regSumW Ti (fun s' => s' == s) fun y => eqAtF r y * eqAtF X (w y) := by
  unfold regSumF regSumW
  simp only [regAffB, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, List.mem_range, beq_iff_eq] at h
  refine congrArg List.sum (List.map_congr_left fun reg hreg => ?_)
  split
  · rename_i hs
    have hs' : reg.src = s := by simpa using hs
    rcases h reg hreg with h1 | h1
    · exact absurd hs' h1
    · exact regTermF_eq r X w reg h1
  · rfl

/-- A region claim with the factored weight. -/
def regClaimFF (Ti : TInst6) (s : YSrc) (w : ℕ → ℕ) (r : List FE2) (v : FE2) : FClaim :=
  ⟨fun X => regSumF Ti s w r X, v⟩

theorem regClaimFF_eq (Ti : TInst6) (s : YSrc) (w : ℕ → ℕ) (h : regAffB Ti s w = true) (r : List FE2) (v : FE2) :
    regClaimFF Ti s w r v = regClaimF Ti s w r v := by
  unfold regClaimFF regClaimF
  congr 1
  funext X
  exact regSumF_eq Ti s w h r X

/-- The four region checks of an instance. -/
def regsOkB (Ti : TInst6) : Bool :=
  regAffB Ti .com Ti.comW && regAffB Ti .ks Ti.ksW && regAffB Ti .sflat Ti.sflatW && regAffB Ti .sigma Ti.sigmaW

/-- The typed claims with the factored region claims. -/
def typedClaimsFX (Ti : TInst6) (ry rv : List FE2) : List FClaim × List FClaim :=
  ([regClaimFF Ti .sflat Ti.sflatW ry (rv.getD 1 0), regClaimFF Ti .sigma Ti.sigmaW ry (rv.getD 2 0)],
    [regClaimFF Ti .com Ti.comW ry (rv.getD 0 0), regClaimFF Ti .ks Ti.ksW ry (rv.getD 3 0)])

theorem typedClaimsFX_eq (Ti : TInst6) (h : regsOkB Ti = true) : typedClaimsFX Ti = typedClaimsF Ti := by
  simp only [regsOkB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hc, hk⟩, hsf⟩, hs⟩ := h
  funext ry rv
  simp only [typedClaimsFX, typedClaimsF, regClaimFF_eq Ti _ _ hc, regClaimFF_eq Ti _ _ hk,
    regClaimFF_eq Ti _ _ hsf, regClaimFF_eq Ti _ _ hs]

/-- `fTypedProgE` with the factored claims. -/
def fTypedProgEX (Ti : TInst6) (_L : Lvm.M3.Lay) (pw : ℕ → FK) (tab : List FE2 → FE2) (accP : List FE2)
    (accY : FE2) : VF (List FClaim × List FClaim) :=
  VF.bind fZero fun z => VF.bind (fWire Ti pw z.2) fun w =>
  VF.bind (fAcc tab accY accP (z.1 ++ w.1) w.2.1) fun _ =>
  VF.pure (typedClaimsFX Ti w.1 w.2.2)

/-- **The fast typed phase with the factored region claims.** -/
def fTypedPhase6X (sh : Lvm6.Shape) (i : TyInst6) (tab : List FE2 → FE2) : VF (List FClaim) :=
  if sh.M = Lvm6.Ty.L6.nuMain then
    VF.bind (fTypedProgEX i.Ti Lvm6.Ty.L6 i.pw tab (i.acc.1.map FE2.ofE2) (FE2.ofE2 i.acc.2)) fun out =>
      VF.pure (out.1.map recClaimF ++ out.2)
  else fun _ _ => none

theorem fTypedPhase6X_eq (sh : Lvm6.Shape) (i : TyInst6) (h : regsOkB i.Ti = true) (tab : List FE2 → FE2) :
    fTypedPhase6X sh i tab = fTypedPhase6 sh i tab := by
  unfold fTypedPhase6X fTypedPhase6 fTypedProgEX fTypedProgE
  rw [typedClaimsFX_eq i.Ti h]

/-- **The typed phase's twin with the factored region claims**, any evaluator with `PhiOk`. -/
theorem tw_typedPhase6X (sh : Lvm6.Shape) (i : TyInst6) (hlay : Lvm6.QD.TyLayOk i.Ti) (h : regsOkB i.Ti = true)
    {tab : List FE2 → FE2} (htab : PhiOk tab i.Ti.Q i.Ti.lay) :
    TwinF (List.map FClaim.dec) (typedPhase6 sh i) (fTypedPhase6X sh i tab) := by
  rw [fTypedPhase6X_eq sh i h]
  exact tw_typedPhase6 sh i hlay htab

end Lvm6.V

end ScopeLvm6VPhiReg

section ScopeSmallCapsMap




set_option autoImplicit false

namespace Multiproof.SmallCaps

open Lvm6 Lvm6.Q Multiproof.Plan

def inside (o : Open6Q) (i : Nat) : Prop := o.i0 ≤ i ∧ i < o.i0 + width o

instance insideDecidable (o : Open6Q) (i : Nat) : Decidable (inside o i) := by
  unfold inside
  infer_instance

def o0 : Open6Q := ⟨989, 56, 256, 19, 21, 978, 6, 2, 32⟩
def o1 : Open6Q := ⟨2140, 38, 256, 17, 19, 2132, 6, 960, 32⟩
def o2 : Open6Q := ⟨2839, 26, 512, 15, 17, 2835, 7, 2118, 32⟩

theorem opensConcrete : opensTabP17 = [o0, o1, o2] := rfl

def sendWithin (o : Open6Q) (i : Nat) : Nat :=
  o.i0 + Geometry.toLayers o.t (1 + o.path) (i - o.i0)

def toSigned (i : Nat) : Nat :=
  if inside o0 i then sendWithin o0 i
  else if inside o1 i then sendWithin o1 i
  else if inside o2 i then sendWithin o2 i
  else i

theorem toSigned_inside {i : Nat} {o : Open6Q} (ho : o ∈ opensTabP17) (hi : inside o i) :
    toSigned i = sendWithin o i := by
  simp only [opensConcrete, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl
  · simp [toSigned, hi]
  · have h0 : ¬ inside o0 i := by
      change ¬ (989 ≤ i ∧ i < 2109)
      change 2140 ≤ i ∧ i < 2824 at hi
      omega
    simp [toSigned, h0, hi]
  · have h0 : ¬ inside o0 i := by
      change ¬ (989 ≤ i ∧ i < 2109)
      change 2839 ≤ i ∧ i < 3255 at hi
      omega
    have h1 : ¬ inside o1 i := by
      change ¬ (2140 ≤ i ∧ i < 2824)
      change 2839 ≤ i ∧ i < 3255 at hi
      omega
    simp [toSigned, h0, h1, hi]

theorem toSigned_outside {i : Nat} (hi : ∀ o ∈ opensTabP17, ¬ inside o i) :
    toSigned i = i := by
  simp only [opensConcrete] at hi
  simp [toSigned, hi o0 (by simp), hi o1 (by simp), hi o2 (by simp)]

theorem row_index_inside {o : Open6Q} {row slot : Nat}
    (hr : row < o.t) (hs : slot ≤ o.path) :
    inside o (o.i0 + Geometry.rowIndex (1 + o.path) row slot) := by
  unfold inside Geometry.rowIndex width
  constructor
  · omega
  · have h := Nat.mul_le_mul_right (1 + o.path) (show row + 1 ≤ o.t by omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm o.t] at h
    omega

theorem lay_index_inside {o : Open6Q} {row slot : Nat}
    (hr : row < o.t) (hs : slot ≤ o.path) :
    inside o (o.i0 + Geometry.layerIndex o.t row slot) := by
  unfold inside Geometry.layerIndex width
  constructor
  · omega
  · have h := Nat.mul_le_mul_right o.t (show slot + 1 ≤ 1 + o.path by omega)
    rw [Nat.add_mul, Nat.one_mul] at h
    omega

theorem toSigned_at {o : Open6Q} (ho : o ∈ opensTabP17) {row slot : Nat}
    (hr : row < o.t) (hs : slot ≤ o.path) :
    toSigned (o.i0 + Geometry.rowIndex (1 + o.path) row slot) =
      o.i0 + Geometry.layerIndex o.t row slot := by
  rw [toSigned_inside ho (row_index_inside hr hs), sendWithin, Nat.add_sub_cancel_left,
    Geometry.toLayers_at _ (by omega)]

theorem rowCoordinates {o : Open6Q} {i : Nat} (h : inside o i) :
    ∃ row slot, row < o.t ∧ slot ≤ o.path ∧ i = o.i0 + Geometry.rowIndex (1 + o.path) row slot := by
  unfold inside width at h
  refine ⟨(i - o.i0) / (1 + o.path), (i - o.i0) % (1 + o.path), ?_, ?_, ?_⟩
  · rw [Nat.div_lt_iff_lt_mul (by omega), Nat.mul_comm]
    omega
  · have := Nat.mod_lt (i - o.i0) (show 0 < 1 + o.path by omega)
    omega
  · rw [Geometry.rowIndex, Nat.div_add_mod', Nat.add_sub_of_le h.1]

theorem signedReplaced :
    signedPlan = replaceGroup (replaceGroup (replaceGroup planP17 o0) o1) o2 := by
  exact Lvm6.Memo.eq_of_beq (by decide +kernel)

theorem rawCount : planP17.length = 3263 := by decide +kernel

theorem rawOutside_same {i : Nat} (hi : ∀ o ∈ opensTabP17, ¬ inside o i) :
    signedPlan.getD i default = planP17.getD i default := by
  have h0 : o0.i0 + width o0 ≤ planP17.length := by rw [rawCount]; decide +kernel
  have h1 : o1.i0 + width o1 ≤ (replaceGroup planP17 o0).length := by
    rw [replace_length _ _ h0, rawCount]
    decide +kernel
  have h2 : o2.i0 + width o2 ≤ (replaceGroup (replaceGroup planP17 o0) o1).length := by
    rw [replace_length _ _ h1, replace_length _ _ h0, rawCount]
    decide +kernel
  have one (P : List PE6) (o : Open6Q) (ho : o ∈ opensTabP17)
      (fit : o.i0 + width o ≤ P.length) : (replaceGroup P o).getD i default = P.getD i default := by
    have outside := hi o ho
    unfold inside at outside
    by_cases before : i < o.i0
    · exact replace_earlier P o before (by omega)
    · exact replace_later P o (by omega) (by omega)
  rw [signedReplaced, one _ o2 (by simp [opensConcrete]) h2,
    one _ o1 (by simp [opensConcrete]) h1, one _ o0 (by simp [opensConcrete]) h0]

theorem rawOpenOK : opensOK planP17 opensTabP17 = true := by
  rw [← planOf_P17_eq, ← opensP17_eq]
  exact opensOKP17

theorem signedSameEntry (i : Nat) (hi : i < planP17.length) :
    toSigned i < signedPlan.length ∧ signedPlan.getD (toSigned i) default = planP17.getD i default := by
  by_cases opened : ∃ o ∈ opensTabP17, inside o i
  · obtain ⟨o, ho, h⟩ := opened
    obtain ⟨r, y, hr, hy, ei⟩ := rowCoordinates h
    have addr : toSigned i = o.i0 + Geometry.layerIndex o.t r y := by
      rw [ei]
      exact toSigned_at ho hr hy
    have lim := (List.all_eq_true.mp opening_bounds) _ ho
    simp only [decide_eq_true_eq] at lim
    have a := lay_index_inside hr hy
    unfold inside width at a
    unfold openWidths at lim
    refine ⟨by rw [addr]; omega, ?_⟩
    rw [addr, checkKinds_at (List.all_eq_true.mp kindsChecked _ ho) hr hy, ei]
    unfold Geometry.rowIndex
    rw [opensOK_at rawOpenOK ho (by
      have hh := Nat.mul_le_mul_right (1 + o.path) (show r + 1 ≤ o.t by omega)
      rw [Nat.add_mul, Nat.one_mul] at hh
      omega), o.plan_getD hr (by omega)]
    rfl
  · have outside : ∀ o ∈ opensTabP17, ¬ inside o i := fun o ho h => opened ⟨o, ho, h⟩
    rw [toSigned_outside outside]
    exact ⟨by rw [signedCount, ← rawCount]; exact hi, rawOutside_same outside⟩

noncomputable def referenceIndices (x : PE6 × Nat) : Bool :=
  let (entry, i) := x
  match entry.k with
  | .fs st _ => decide (st < 3263 ∧ toSigned st = st)
  | .node pd _ _ _ cap =>
    decide (pd < 3263 ∧ toSigned pd = pd ∧ i ≠ 0 ∧
      toSigned (i - 1) = parentEntry opensTabP17 (toSigned i)) &&
    match cap with
    | none => true
    | some (ce, _, _) => decide (ce < 3263 ∧ toSigned ce = ce)
  | _ => true

theorem referencesChecked : planP17.zipIdx.all referenceIndices = true := by
  decide +kernel

theorem reference_at {i : Nat} (hi : i < planP17.length) :
    referenceIndices (planP17.getD i default, i) = true := by
  apply (List.all_eq_true.mp referencesChecked)
  rw [List.mem_zipIdx_iff_getElem?]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem signedScheduleMap :
    ScheduleMap planP17 signedPlan toSigned (parentEntry opensTabP17) := by
  refine ⟨fun i hi => (signedSameEntry i hi).1, fun i hi => (signedSameEntry i hi).2, ?_, ?_, ?_⟩
  · decide +kernel
  · intro i hi st g e
    have h := reference_at hi
    simpa only [referenceIndices, e, decide_eq_true_eq, rawCount] using h
  · intro i hi pd sh ht lvl cap e
    have h := reference_at hi
    simp only [referenceIndices, e, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [rawCount]
    refine ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2, ?_⟩
    rintro ce co path rfl
    exact of_decide_eq_true h.2

end Multiproof.SmallCaps

end ScopeSmallCapsMap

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

theorem ev2_headD_of {l : List C2} {L : List E2} (h : l.map (ev2 M) = L) (hl : 0 < L.length) :
    ev2 M (l.headD default) = L.headD 0 := by
  cases l with
  | nil => subst h; simp at hl
  | cons x xs => subst h; rfl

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

/-- The items of the multi-segment sponge caller and its core, part by part. -/
theorem spItemsMulti_split (h : ℕ) :
    Lvm6.KB.spItemsB h =
      spHeadItemsMulti h ++ (rep 3 (Lvm6.KB.layerItemsB h) ++ (midItemsMulti ++ spEndItemsMulti)) := by
  simp only [Lvm6.KB.spItemsB, Lvm6.KB.coreItemsB, Lvm6.KB.headCoreItemsB, spHeadItemsMulti,
    midItemsMulti, spEndItemsMulti, List.cons_append, List.nil_append, List.append_assoc]

/-- `spRestMulti` with the middle-state opening as `midProgMulti`. -/
theorem spRestMulti_eq (h : ℕ) (x : SpHeadV) : spRestMulti h x =
    Lvm6.KB.layers6Multi h (List.range 3)
      (Lvm6.KB.firstClaimB x.1 (x.2.2.1.take 3) (x.2.2.1.drop 3) x.2.1 x.2.2.2) >>= fun claim ↦
    midProgMulti (x.2.2.1.take 3) (x.2.2.1.drop 3) x.2.2.2 >>= fun r ↦
    Lvm6.KB.spongeEnd6Multi h claim >>= fun en ↦
    pure (x.1, x.2.1, (⟨x.2.2.1, x.2.2.2, claim, r.1, r.2⟩, en)) := by
  simp only [spRestMulti, midProgMulti, bind_assoc, pure_bind]

/-- The first claim's cells for zero-RMFE multi-segment (`3` segment bits, `5` lane bits). -/
def claim0Multi (value : C2) (mu inst sl : List C2) : ClaimC :=
  ⟨value, mu, inst ++ sl.take 3, .first (sl.drop 3)⟩

theorem claim0Multi_rep (value : C2) (mu inst sl : List C2) (cst : E2) (out : List E2)
    (hmu : mu.map (ev2 M) = (Lvm6.KB.firstClaimB (inst.map (ev2 M)) ((sl.map (ev2 M)).take 3)
      ((sl.map (ev2 M)).drop 3) out cst).mu)
    (hv : ev2 M value = (Lvm6.KB.firstClaimB (inst.map (ev2 M)) ((sl.map (ev2 M)).take 3)
      ((sl.map (ev2 M)).drop 3) out cst).value) :
    ClaimRep M (claim0Multi value mu inst sl)
      (Lvm6.KB.firstClaimB (inst.map (ev2 M)) ((sl.map (ev2 M)).take 3) ((sl.map (ev2 M)).drop 3) out cst) :=
  ⟨hv, hmu, by simp [claim0Multi, Lvm6.KB.firstClaimB, List.map_take], by
    simp [claim0Multi, wOf, Lvm6.KB.firstClaimB]⟩

/-- **The multi-segment sponge caller gadget** for `2^h` rows, lanes from `a`. -/
def spG6Multi (h a : ℕ) (gate : Cell) : BM SpOutC :=
  let q1 := layEnd (spHeadItemsMulti h) a
  let q2 := layEnd (rep 3 (Lvm6.KB.layerItemsB h)) q1
  spHeadGMulti h a >>= fun hd ↦
  layers6MultiG h q1 (claim0Multi hd.value hd.mu hd.r hd.sl) gate >>= fun cl ↦
  spMidGMulti q2 hd.cst (hd.sl.take 3) hd.lanes gate >>= fun om ↦
  En.spEndMultiG h (layEnd midItemsMulti q2) cl gate >>= fun en ↦
  pure ⟨hd.r, hd.v, om.1, om.2, en.2.1, en.2.2⟩

/-- **CB-2 multi-segment: the sponge caller gadget re-executes `KB.spCaller6Multi h`.** -/
theorem spHarMulti : SpHarMultiStmt spG6Multi := by
  refine fun h hh a gate ↦ (har_iff _ _ _ _ _).2 fun c M hg ↦ ?_
  rw [spItemsMulti_split h, layItems_append, layItems_append, layItems_append, spCaller6Multi_head]
  unfold spG6Multi
  refine hsA_bind (hsA_of_hs (spHeadMulti_runs (c := c) (M := M) h a)) fun hd hhd ↦ ?_
  refine hsA_mono (hsA_forall (R := fun x ↦ SpHeadRepMulti M hd x ∧ x = spHeadValsMulti M h a) fun x hx ↦ ?_)
    fun o hp ↦ runs_bind (runs_and hhd (runs_spHeadMulti M h a)) hp
  obtain ⟨⟨hr, hv, hsl, hcst, hlan, hmu, hval⟩, hxx⟩ := hx
  have hsl8 : x.2.2.1.length = 8 := by rw [hxx]; simp [spHeadValsMulti, draws]
  have hrl : x.1.length = h := by rw [hxx]; simp [spHeadValsMulti, gdraws]
  have hrep0 := claim0Multi_rep (M := M) hd.value hd.mu hd.r hd.sl x.2.2.2 x.2.1
    (by rw [hmu, hr, hsl]) (by rw [hval, hr, hsl])
  rw [hr, hsl] at hrep0
  have hpt0 : (claim0Multi hd.value hd.mu hd.r hd.sl).point.length = h + 3 := by
    have h1 := congrArg List.length hr
    have h2 := congrArg List.length hsl
    simp only [List.length_map] at h1 h2
    simp only [claim0Multi, List.length_append, List.length_take]
    omega
  rw [spRestMulti_eq h]
  refine hsA_bind (layers6MultiG_runs h hh _ _ gate hg hpt0 _ hrep0) fun cl hcl ↦ ?_
  have hmid := spMidMulti_har (c := c) (M := M)
    (layEnd (rep 3 (Lvm6.KB.layerItemsB h)) (layEnd (spHeadItemsMulti h) a))
    hd.cst (hd.sl.take 3) hd.lanes (x.2.2.1.take 3) (x.2.2.1.drop 3)
    (by simp [hsl8]) (by rw [List.map_take, hsl]) (by simp [hsl8]) hlan gate hg
  rw [hcst] at hmid
  refine hsA_bind hmid fun om hom ↦ ?_
  refine hsA_bind (hsA_forall (R := fun cl' ↦ ClaimRep M cl cl' ∧ cl.point.length = h + 3 ∧ LtS cl.w)
    fun cl' hc ↦ En.spEndMulti_har h hh _ cl gate c M hg hc.2.1 hc.2.2 cl' hc.1) fun en hen ↦ hsA_pure ?_
  refine runs_bind hcl fun cl' hcl' ↦ runs_bind hom fun r hr' ↦
    runs_bind' (List.append_nil _).symm (hen cl' hcl') fun e he ↦ runs_pure ?_
  exact ⟨hr, hv, hr'.1.symm, hr'.2.symm, he.2.1, he.2.2⟩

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

/-! ## The final-polynomial gadget -/

/-- The number of `Ŵ_i`, `X_j` a position needs: `κ + 1`, `ℓ`, `2^κ`. -/
def fpN (κ ℓ : ℕ) : ℕ := max (max (κ + 1) ℓ) (2 ^ κ)

/-- **The class prelude**: a zero and a one (from the gate's cell), the constants `W_i(e_i)^{±1}`. -/
def fpPre (κ ℓ : ℕ) (gate : Cell) : BM (C2 × C2 × (List C2 × List C2)) :=
  g2Zero ⟨gate, gate⟩ >>= fun z ↦ g2Const 1 z >>= fun one ↦ wConsts z (fpN κ ℓ) >>= fun k ↦
    pure (z, one, k)

theorem hs_fpPre (κ ℓ : ℕ) (gate : Cell) :
    Hs c M (fpPre κ ℓ gate) fun e ↦ ev2 M e.1 = 0 ∧ ev2 M e.2.1 = 1 ∧
      ConstsOK M e.1 (fpN κ ℓ) e.2.2 :=
  hs_bind (hs_g2Zero _) fun z hz0 ↦ hs_bind (hs_g2Const 1 z) fun _ hone ↦
    hs_bind (hs_wConsts (ev2_zero hz0) _) fun _ hk ↦ hs_pure ⟨ev2_zero hz0, ev2_one' hone, hk⟩

/-- **The final polynomial at one position**, one instance (`pc` a `K` cell holding `a = K(p)`,
`sc` the scalars' cells): `Ŵ_κ(a)·Σ_{j<ℓ} s_{2^κ+j} X_j(a) + Σ_{j<2^κ} s_j X_j(a)`. -/
def fpAt (z one : C2) (k : List C2 × List C2) (ℓ κ : ℕ) (sc : List C2) (pc : Cell) : BM C2 :=
  vChain z k.1 (fpN κ ℓ - 1) 0 ⟨pc, z.re⟩ >>= fun ws ↦
  mapB (fun i ↦ nStep z (k.2.getD i z) (ws.getD i z)) (List.range (fpN κ ℓ)) >>= fun nws ↦
  mapB (novG z one nws) (List.range (fpN κ ℓ)) >>= fun novs ↦
  g2Dot z ((List.range ℓ).map fun j ↦ (sc.getD (2 ^ κ + j) z, novs.getD j z)) >>= fun d ↦
  g2Mul (nws.getD κ z) d z >>= fun hv ↦
  g2Dot hv ((List.range (2 ^ κ)).map fun j ↦ (sc.getD j z, novs.getD j z))

theorem hs_fpAt {z one : C2} (hz : ev2 M z = 0) (hone : ev2 M one = 1) (k : List C2 × List C2)
    (ℓ κ : ℕ) (hk : ConstsOK M z (fpN κ ℓ) k) (sc : List C2) (pc : Cell) :
    Hs c M (fpAt z one k ℓ κ sc pc) fun o ↦ ev2 M o = fpV κ ℓ (sc.map (ev2 M)) (kv M pc) := by
  have hzk := kv_re_zero hz
  have hx0 : ev2 M ⟨pc, z.re⟩ = algebraMap K E2 (vanishingAt 0 (kv M pc)) := by
    rw [ev2_mk, hzk, vanishingAt_zero_idx]
    rfl
  have hN : κ + 1 ≤ fpN κ ℓ ∧ ℓ ≤ fpN κ ℓ ∧ 2 ^ κ ≤ fpN κ ℓ := by
    unfold fpN
    omega
  have hn1 : 0 + (fpN κ ℓ - 1) ≤ fpN κ ℓ := by omega
  refine hs_bind (hs_vChain hz k.1 _ (fun i hi ↦ (hk i hi).1) (kv M pc) _ 0 _ hn1 hx0) fun ws hws ↦
    hs_bind (hs2_mapB _ (fun i ↦ algebraMap K E2 (normVanishingAt i (kv M pc))) _ fun i hi ↦
      hs_nStep hz i _ _ _ (hk i (List.mem_range.mp hi)).2 (by
        have := List.mem_range.mp hi
        rw [hws i (by omega), zero_add])) fun nws hnws ↦ ?_
  have hn : ∀ i < fpN κ ℓ, ev2 M (nws.getD i z) =
      algebraMap K E2 (normVanishingAt i (kv M pc)) := fun i hi ↦ by
    rw [ev2_getDz hnws hz, getD_range_map _ _ hi]
  refine hs_bind (hs2_mapB _ (fun s ↦ algebraMap K E2 (novelAt s (kv M pc))) _ fun s hs ↦
    hs_novG hz hone _ nws hn s (List.mem_range.mp hs)) fun novs hnovs ↦
    hs_bind (hs2_dot z _) fun d hd ↦ hs_bind (hs2_mul _ d z) fun hv hhv ↦
    hs_mono (hs2_dot hv _) fun o ho ↦ ?_
  have hnv : ∀ j < fpN κ ℓ, ev2 M (novs.getD j z) = algebraMap K E2 (novelAt j (kv M pc)) :=
    fun j hj ↦ by rw [ev2_getDz hnovs hz, getD_range_map _ _ hj]
  have hsc : ∀ j, ev2 M (sc.getD j z) = (sc.map (ev2 M)).getD j 0 := ev2_getDz (l := sc) rfl hz
  have e1 : (((List.range ℓ).map fun j ↦ (sc.getD (2 ^ κ + j) z, novs.getD j z)).map
      fun e ↦ ev2 M e.1 * ev2 M e.2) = (List.range ℓ).map fun j ↦
        (sc.map (ev2 M)).getD (2 ^ κ + j) 0 * algebraMap K E2 (novelAt j (kv M pc)) := by
    rw [List.map_map]
    refine List.map_congr_left fun j hj ↦ ?_
    simp only [Function.comp_apply]
    rw [hsc, hnv j (by have := List.mem_range.mp hj; omega)]
  have e2 : (((List.range (2 ^ κ)).map fun j ↦ (sc.getD j z, novs.getD j z)).map
      fun e ↦ ev2 M e.1 * ev2 M e.2) = (List.range (2 ^ κ)).map fun j ↦
        (sc.map (ev2 M)).getD j 0 * algebraMap K E2 (novelAt j (kv M pc)) := by
    rw [List.map_map]
    refine List.map_congr_left fun j hj ↦ ?_
    simp only [Function.comp_apply]
    rw [hsc, hnv j (by have := List.mem_range.mp hj; omega)]
  rw [ho, hhv, hd, e1, e2, hz, zero_add, add_zero, hn κ (by omega), fpV]
  ring

/-- **The deployed final-polynomial gadget**: the prelude, then one `fpAt` instance per position. -/
def fpGen (κ ℓ : ℕ) (sc : List C2) (ps : List Cell) (gate : Cell) : BM (List C2) :=
  fpPre κ ℓ gate >>= fun e ↦
    mapB (fun k ↦ fpAt e.1 e.2.1 e.2.2 ℓ κ sc (ps.getD k gate)) (List.range ps.length)

/-- **`FpAt` for the deployed final level.** -/
theorem fpGen_ok (κ ℓ h kq t cc : ℕ) (hκ : κ < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64) (hh : h ≤ 64)
    (hc : 0 < cc) (hch : cc * h ≤ 128) (ht : t ≤ (kq + 1) * cc) :
    FpAt (Whir.finE2 κ ℓ h kq t cc hκ hℓ hℓ' hh hc hch ht) (fpGen κ ℓ) := by
  intro c M sc ps gate _
  refine hsA_of_hs (hs_bind (hs_fpPre κ ℓ gate) fun e he ↦ ?_)
  obtain ⟨hz, hone, hk⟩ := he
  refine hs_mono (hs2_mapB _ (fun k ↦ fpV κ ℓ (sc.map (ev2 M)) (kv M (ps.getD k gate))) _
    fun k _ ↦ hs_fpAt hz hone e.2.2 ℓ κ hk sc _) fun fs hfs p hp ↦ ?_
  have hlen : ps.length = (Whir.finE2 κ ℓ h kq t cc hκ hℓ hℓ' hh hc hch ht).t := by
    simpa [posOf] using congrArg List.length hp
  rw [hfs]
  apply List.ext_getElem
  · simp [hlen]
  intro k h1 _
  have hk : k < (Whir.finE2 κ ℓ h kq t cc hκ hℓ hℓ' hh hc hch ht).t := by simpa [hlen] using h1
  have hpk : kToNat (kv M ps[k]) = (p ⟨k, hk⟩ : ℕ) := by
    have e := congrArg (fun l ↦ l[k]?) hp
    simp only [posOf, List.getElem?_map, List.getElem?_eq_getElem (by omega : k < ps.length),
      List.getElem?_ofFn, Option.map_some] at e
    simp only [hk, ↓reduceDIte] at e
    exact Option.some.inj e
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  rw [List.getD_eq_getElem _ _ (by omega : k < ps.length)]
  show fpV κ ℓ _ (kv M ps[k]) =
    (Whir.fpolyE κ ℓ (sc.map (ev2 M)) Whir.lane0).eval (Whir.domE h hh (p ⟨k, hk⟩))
  rw [domE_apply, ← hpk, ofBits_kToNat, eval_fpolyE]

/-! ## The `Ŵ` gadget of the glue's query terms -/

/-- **`Ŵ_i(K(x))`, `i < n`**, at a position cell `x` (one instance per position): a zero from the
gate's cell, the class constants `W_i(e_i)^{±1}`, CCV's chain `W_i(a)` and `Ŵ_i(a)`. -/
def whGen (n : ℕ) (x gate : Cell) : BM (List C2) :=
  g2Zero ⟨gate, gate⟩ >>= fun z ↦ wConsts z n >>= fun k ↦
    vChain z k.1 (n - 1) 0 ⟨x, z.re⟩ >>= fun ws ↦
      mapB (fun i ↦ nStep z (k.2.getD i z) (ws.getD i z)) (List.range n)

/-- **`WhAt` for the deployed `Ŵ` gadget.** -/
theorem whGen_ok (n : ℕ) : WhAt n (whGen n) := by
  intro c M x gate _
  refine hsA_of_hs (hs_bind (hs_g2Zero _) fun z hz0 ↦ hs_bind (hs_wConsts (ev2_zero hz0) n)
    fun k hk ↦ ?_)
  have hz := ev2_zero (M := M) hz0
  have hx0 : ev2 M ⟨x, z.re⟩ = algebraMap K E2 (vanishingAt 0 (kv M x)) := by
    rw [ev2_mk, kv_re_zero hz, vanishingAt_zero_idx]
    rfl
  refine hs_bind (hs_vChain hz k.1 n (fun i hi ↦ (hk i hi).1) (kv M x) (n - 1) 0 _ (by omega) hx0)
    fun ws hws ↦ hs_mono (hs2_mapB _ (fun i ↦ algebraMap K E2 (normVanishingAt i (kv M x))) _
      fun i hi ↦ hs_nStep hz i _ _ _ (hk i (List.mem_range.mp hi)).2 (by
        have := List.mem_range.mp hi
        rw [hws i (by omega), zero_add])) fun r hr ↦ ?_
  rw [hr, ofBits_kToNat]

/-- **CC-8g at the deployed `Ŵ` gadget.** -/
theorem glueHarE (κ' ℓ' ko t h ℓ : ℕ) (hκ : 0 + ℓ' + κ' = ko + 1) (w : Whir.WtE.Wt (0 + ℓ))
    (Pre : Mem → Prop) (wGp : List RndC → List C2 → Cell → BM C2) (hwok : Whir.wokE (ko + 1) ℓ w)
    (hwp : WAt Pre w wGp) (rcP : List RndC) (rs : List (Whir.Rnd E2)) (oc : TailOutC)
    (o : Whir.TailOut E2 ko t (2 ^ h)) (hl : rs.length = ℓ) :
    WAt (ℓ := ℓ') (fun M ↦ Pre M ∧ RndsRep M rcP rs ∧ TailRep M oc o)
      (Whir.wGlueE κ' ℓ' ko t h (Whir.wFolds Whir.WtE ℓ rs w) o)
      (glueG wGp (whGen (ko + 1)) rcP oc) :=
  glueHar κ' ℓ' ko t h ℓ hκ w Pre wGp _ hwok hwp (whGen_ok (ko + 1)) rcP rs oc o hl

/-! ## CC-8 at the deployed final level -/

/-- **CC-8 at `finE2`**: with CC-3a's position gadget, the row fold `fvGen` and `fpGen`, for any
weight gadget meeting `WAt Pre w` (the glue chain `glueG` over the levels, `Lvm6QCFinW`) with `w.1 = κ`, the final
level's generator re-executes `finP WtE chalE2 (finE2 …) g gq i ℓ (fvE false h ℓ hh) (chkE gT κ) w σ`
and on memories with `Pre` where `σc` holds `σ` the program returns `true`. -/
theorem finHarE (B κ ℓ h kq t cc : ℕ) (hκ : κ < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64) (hh : h ≤ 64)
    (hc : 0 < cc) (hch : cc * h ≤ 128) (ht : t ≤ (kq + 1) * cc)
    (w : Whir.WtE.Wt (0 + ℓ)) (Pre : Mem → Prop) (wG : List RndC → List C2 → Cell → BM C2)
    (hw : WAt Pre w wG) (hwκ : w.1 = κ) (g gq gT i : ℕ) (hg : g ≤ 64) (hgq : gq ≤ 64) (hgT : gT ≤ 64)
    (lev : Level) (wdI a : ℕ) (σ : E2) (σc : C2) (gate : Cell) :
    HarO gate (finGen (2 ^ κ + ℓ) t (posGen B h cc kq t) (fun rc ↦ fvGen h ℓ κ rc) (fpGen κ ℓ) wG
        g gT κ ℓ lev wdI a σc gate)
      (Whir.finP Whir.WtE Whir.chalE2 (Whir.finE2 κ ℓ h kq t cc hκ hℓ hℓ' hh hc hch ht) g gq i ℓ
        (Whir.fvE false h ℓ hh) (Whir.chkE gT κ) w σ)
      (layFin (2 ^ κ + ℓ) kq t κ lev wdI g gq gT ℓ a)
      fun M _ out ↦ Pre M → ev2 M σc = σ → out = true :=
  finHar (Whir.finE2 κ ℓ h kq t cc hκ hℓ hℓ' hh hc hch ht) (Whir.fvE false h ℓ hh)
    (posGen B h cc kq t) (fun rc ↦ fvGen h ℓ κ rc) (fpGen κ ℓ) ℓ w Pre wG
    (posE2Har B h cc kq t hc ht hch hh) (fvGen_ok h ℓ κ hh) (fpGen_ok κ ℓ h kq t cc hκ hℓ hℓ' hh hc hch ht)
    hw g gq gT i κ hg hgq hgT hwκ lev wdI a σ σc gate

end Lvm6.QC

end ScopeLvm6QCFinE

section ScopeLvm6VS1Mb
-- New for lvm6 (VS1): pass-through alias for `fTypedPhase6X` after removing the mini-bus.


/-!
# VS1: typed phase pass-through

With the mini-bus removed, `fTypedPhase6XH` is `fTypedPhase6X`.
-/

set_option autoImplicit false

namespace Lvm6.V

open Lvm6.Ty (TyInst6)

/-- **`fTypedPhase6X` pass-through** (no mini-bus). -/
def fTypedPhase6XH (sh : Lvm6.Shape) (i : TyInst6) (tab : List Lvm.FE2 → Lvm.FE2) : VF (List FClaim) :=
  fTypedPhase6X sh i tab

theorem fTypedPhase6XH_eq : fTypedPhase6XH = fTypedPhase6X := rfl

end Lvm6.V

end ScopeLvm6VS1Mb

section ScopeSmallCapsLink



set_option autoImplicit false

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.Replay Lvm.QLink Lvm.Loop Lvm.Loop.Build Lvm6 Lvm6.Q Multiproof.Plan

noncomputable def semanticTrace (ws : List Word) : Trace :=
  toCanonical planP17.length toSigned (decode6 signedPlan ws)

noncomputable def physicalTrace (ws : List Word) : Trace := decode6 signedPlan ws

theorem signedHeader (ws : List Word) :
    Lvm6.Q.hdrOf6 (semanticTrace ws) = Lvm6.Q.hdrOf6 (physicalTrace ws) := by
  have h : toSigned 1 = 1 := by
    apply toSigned_outside
    intro o ho
    rw [opensConcrete] at ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl <;> decide +kernel
  have hraw : 1 < planP17.length := by rw [rawCount]; decide
  have hs : 1 < (physicalTrace ws).length := by
    unfold physicalTrace
    rw [decode6_length, signedCount]
    decide
  have hc : 1 < (semanticTrace ws).length := by simpa [semanticTrace] using hraw
  have get (tr : Trace) (hi : 1 < tr.length) :
      tr.getD 1 dflt = tr.getD 1 default := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  unfold Lvm6.Q.hdrOf6 qOf
  rw [get _ hc, get _ hs]
  unfold semanticTrace
  rw [toCanonical_at _ _ _ hraw, h]
  rfl

theorem signedChildHeader (vk c : Digest) (ws : List Word) :
    ChildHdr6 vk c (semanticTrace ws) ↔ ChildHdr6 vk c (physicalTrace ws) := by
  unfold ChildHdr6
  rw [signedHeader]


theorem nodeParentEarlier :
    ∀ i < signedPlan.length, ∀ pd sh ht lvl cap,
      (signedPlan.getD i default).k = .node pd sh ht lvl cap → parentEntry opensTabP17 i < i := by
  intro i hi pd sh ht lvl cap e
  obtain ⟨k, o, row, slot, h₀, h₁, h₂, h₃, h₄, ek, el, ep⟩ :=
    signedSites i hi (by rw [e]; rfl)
  have slotPos : slot ≠ 0 := by
    rintro rfl
    rw [ek, openingKind, if_pos rfl] at e
    cases e
  exact (ep slotPos).1

theorem signedStreamSound {lay : Layout6} {ws : List Word} {ctx : Ctx} {M : Mem}
    (hQ : QOk6 signedPlan opensTabP17 lay) (hin : QIn6 signedPlan opensTabP17 lay ws M)
    (hProj : ProjectedLinks signedPlan lay opensTabP17 M)
    (hws : 2 ^ lay.m ≤ ws.length) {N : Nat} (hinj : GInj N)
    (hN : ctx.cells .K ≤ N) (hNs : lay.sb + 2 ^ lay.m ≤ N) {pt : Ptr}
    (h : SegsHold ctx M pt (linkProgram signedPlan opensTabP17 lay pt).2)
    (hA : SegsAssert M pt (linkProgram signedPlan opensTabP17 lay pt).2) :
    let c := Lvm.QSig.digAt M.k lay.cp
    (wordsBytes ws).take (hashedLen6 signedPlan) = tagTrace :: traceBytes (physicalTrace ws) ∧
    LinkOk6 planP17 c (semanticTrace ws) ∧
    PadOkB (wordsBytes ws) (hashedLen6 signedPlan) := by
  obtain ⟨lane, pad⟩ := linkProgram_lanes signedStream (by rw [signedCount]; decide) signedSites
    hQ hin hProj hws hinj hN hNs h hA
  have linked := linkOkMapped_of_laneLinkMapped signedStream lane nodeParentEarlier
  exact ⟨stream_of_laneLinkMapped signedStream (by rw [signedCount]; decide) lane,
    canonical_linked signedScheduleMap linked, pad⟩

end Multiproof.SmallCaps

end ScopeSmallCapsLink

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

/-- **The families re-execute the child's phases** (CB-1, CB-2, CB-3, CD's `ty6_har`): with the gate on,
where the rows and gated assertions hold, the tree program, the sponge caller and the link return on every
matching event list with grinds passing (outputs = the gadgets' cells), and the typed conclusion of
`ty6_har` holds at `aTy`. -/
theorem node6E_har (Ti : TInst6) (hok : Ti.Ok) (hlay : TyLayOk Ti) (L : Lvm.M3.Lay) (pubC : ℕ → Cell)
    (ain : List C2) (yIn : C2) (own : List C2) (ownY : C2) (hain : ain.length = phiVarsE)
    (hown : own.length = phiVarsE) (gate : Cell) (hg : gate.val M = 1) :
    HsA c M (node6E Ti pubC ain yIn own ownY gate) fun o ↦
      Runs M (layItems (treeItems 18) aTree) (treeProg 18) (TreeRep M o.tree) ∧
      Runs M (layItems (spItemsB 12) aSp) (spCaller6Multi 12) (SpRep M o.sp) ∧
      Runs M (layItems (linkItems 12) aLink) (ksLinkProgE2 12 10 (rowsBK2 2954 3471 3936)) (LinkRep M o.link) ∧
      (accOut6 (ain.map (ev2 M), ev2 M yIn) (gdraws M (aA aTy) 2) ((o.ty.zero.rx ++ o.ty.wire.ry).map (ev2 M))
          (scal M (aA aTy + 20) (phiVarsE + 1)) (ev2 M (ld2 (aA aTy + 20 + 2 * (phiVarsE + 1) + 1))) =
        (own.map (ev2 M), ev2 M ownY) ∧
      (PhiQE Ti.Q Ti.lay (own.map (ev2 M)) = ev2 M ownY →
        Runs M (layItems tyItems aTy)
          (typedProgE Ti L (fun y ↦ ((pubC y).val M).c₀) (ain.map (ev2 M), ev2 M yIn))
          (fun out ↦ out = typedClaimsE Ti (o.ty.wire.ry.map (ev2 M)) (o.ty.wire.rv.map (ev2 M))))) := by
  unfold node6E
  refine hsA_bind (treeHar 18 (by norm_num) aTree gate c M hg) fun t ht ↦ ?_
  refine hsA_bind (spHarMulti 12 (by norm_num) aSp gate c M hg) fun s hs ↦ ?_
  refine hsA_bind (linkHar 12 10 2954 3471 3936 (by norm_num) (by norm_num) (by norm_num) aLink gate c M hg)
    fun l hl ↦ ?_
  refine hsA_bind (ty6_har Ti hok hlay L pubC ain yIn own ownY hain hown aTy gate hg) fun y hy ↦ ?_
  exact hsA_pure ⟨ht, hs, hl, hy⟩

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

def fpAtShort (z one : C2) (k : List C2 × List C2) (sc : List C2) (pc : Cell) : BM C2 :=
  vChain z k.1 ((7 : ℕ) - 1) 0 ⟨pc, z.re⟩ >>= fun ws ↦
  mapB (fun i ↦ nStep z (k.2.getD i z) (ws.getD i z)) (List.range ((7 : ℕ))) >>= fun nws ↦
  mapB (novG z one nws) (List.range 64) >>= fun novs ↦
  g2Dot z ((List.range 4).map fun j ↦ (sc.getD (64 + j) z, novs.getD j z)) >>= fun d ↦
  g2Mul (nws.getD 6 z) d z >>= fun hv ↦
  g2Dot hv ((List.range (64)).map fun j ↦ (sc.getD j z, novs.getD j z))

theorem hs_fpAtShort {z one : C2} (hz : ev2 M z = 0) (hone : ev2 M one = 1) (k : List C2 × List C2)
    (hk : ConstsOK M z ((7 : ℕ)) k) (sc : List C2) (pc : Cell) :
    Hs c M (fpAtShort z one k sc pc) fun o ↦ ev2 M o = fpV 6 4 (sc.map (ev2 M)) (kv M pc) := by
  have hzk := kv_re_zero hz
  have hx0 : ev2 M ⟨pc, z.re⟩ = algebraMap K E2 (vanishingAt 0 (kv M pc)) := by
    rw [ev2_mk, hzk, vanishingAt_zero_idx]
    rfl
  have hn1 : 0 + ((7 : ℕ) - 1) ≤ (7 : ℕ) := by omega
  refine hs_bind (hs_vChain hz k.1 _ (fun i hi ↦ (hk i hi).1) (kv M pc) _ 0 _ hn1 hx0) fun ws hws ↦
    hs_bind (hs2_mapB _ (fun i ↦ algebraMap K E2 (normVanishingAt i (kv M pc))) _ fun i hi ↦
      hs_nStep hz i _ _ _ (hk i (List.mem_range.mp hi)).2 (by
        have := List.mem_range.mp hi
        rw [hws i (by omega), zero_add])) fun nws hnws ↦ ?_
  have hn : ∀ i < (7 : ℕ), ev2 M (nws.getD i z) =
      algebraMap K E2 (normVanishingAt i (kv M pc)) := fun i hi ↦ by
    rw [ev2_getDz hnws hz, getD_range_map _ _ hi]
  refine hs_bind (hs2_mapB _ (fun s ↦ algebraMap K E2 (novelAt s (kv M pc))) _ fun s hs ↦
    hs_novG_bounded hz hone _ nws hn s (by have := List.mem_range.mp hs; norm_num; omega)) fun novs hnovs ↦
    hs_bind (hs2_dot z _) fun d hd ↦ hs_bind (hs2_mul _ d z) fun hv hhv ↦
    hs_mono (hs2_dot hv _) fun o ho ↦ ?_
  have hnv : ∀ j < 64, ev2 M (novs.getD j z) = algebraMap K E2 (novelAt j (kv M pc)) :=
    fun j hj ↦ by rw [ev2_getDz hnovs hz, getD_range_map _ _ hj]
  have hsc : ∀ j, ev2 M (sc.getD j z) = (sc.map (ev2 M)).getD j 0 := ev2_getDz (l := sc) rfl hz
  have e1 : (((List.range 4).map fun j ↦ (sc.getD (64 + j) z, novs.getD j z)).map
      fun e ↦ ev2 M e.1 * ev2 M e.2) = (List.range 4).map fun j ↦
        (sc.map (ev2 M)).getD (64 + j) 0 * algebraMap K E2 (novelAt j (kv M pc)) := by
    rw [List.map_map]
    refine List.map_congr_left fun j hj ↦ ?_
    simp only [Function.comp_apply]
    rw [hsc, hnv j (by have := List.mem_range.mp hj; omega)]
  have e2 : (((List.range (64)).map fun j ↦ (sc.getD j z, novs.getD j z)).map
      fun e ↦ ev2 M e.1 * ev2 M e.2) = (List.range (64)).map fun j ↦
        (sc.map (ev2 M)).getD j 0 * algebraMap K E2 (novelAt j (kv M pc)) := by
    rw [List.map_map]
    refine List.map_congr_left fun j hj ↦ ?_
    simp only [Function.comp_apply]
    rw [hsc, hnv j (by have := List.mem_range.mp hj; omega)]
  rw [ho, hhv, hd, e1, e2, hz, zero_add, add_zero, hn 6 (by decide), fpV]
  ring

def fpPreShort (gate : Cell) : BM (C2 × C2 × (List C2 × List C2)) :=
  g2Zero ⟨gate, gate⟩ >>= fun z ↦ g2Const 1 z >>= fun one ↦ wConsts z 7 >>= fun k ↦
    pure (z, one, k)

theorem hs_fpPreShort (gate : Cell) :
    Hs c M (fpPreShort gate) fun e ↦ ev2 M e.1 = 0 ∧ ev2 M e.2.1 = 1 ∧
      ConstsOK M e.1 7 e.2.2 :=
  hs_bind (hs_g2Zero _) fun z hz0 ↦ hs_bind (hs_g2Const 1 z) fun _ hone ↦
    hs_bind (hs_wConsts (ev2_zero hz0) _) fun _ hk ↦ hs_pure ⟨ev2_zero hz0, ev2_one' hone, hk⟩

def fpGenShort (sc : List C2) (ps : List Cell) (gate : Cell) : BM (List C2) :=
  fpPreShort gate >>= fun e ↦
    mapB (fun k ↦ fpAtShort e.1 e.2.1 e.2.2 sc (ps.getD k gate)) (List.range ps.length)

/-- **`FpAt` for the deployed final level.** -/
theorem fpGenShort_ok (h kq t cc : ℕ) (hh : h ≤ 64)
    (hc : 0 < cc) (hch : cc * h ≤ 128) (ht : t ≤ (kq + 1) * cc) :
    FpAt (Whir.finE2 6 4 h kq t cc (by decide) (by decide) (by decide) hh hc hch ht) (fpGenShort) := by
  intro c M sc ps gate _
  refine hsA_of_hs (hs_bind (hs_fpPreShort gate) fun e he ↦ ?_)
  obtain ⟨hz, hone, hk⟩ := he
  refine hs_mono (hs2_mapB _ (fun k ↦ fpV 6 4 (sc.map (ev2 M)) (kv M (ps.getD k gate))) _
    fun k _ ↦ hs_fpAtShort hz hone e.2.2 hk sc _) fun fs hfs p hp ↦ ?_
  have hlen : ps.length = (Whir.finE2 6 4 h kq t cc (by decide) (by decide) (by decide) hh hc hch ht).t := by
    simpa [posOf] using congrArg List.length hp
  rw [hfs]
  apply List.ext_getElem
  · simp [hlen]
  intro k h1 _
  have hk : k < (Whir.finE2 6 4 h kq t cc (by decide) (by decide) (by decide) hh hc hch ht).t := by simpa [hlen] using h1
  have hpk : kToNat (kv M ps[k]) = (p ⟨k, hk⟩ : ℕ) := by
    have e := congrArg (fun l ↦ l[k]?) hp
    simp only [posOf, List.getElem?_map, List.getElem?_eq_getElem (by omega : k < ps.length),
      List.getElem?_ofFn, Option.map_some] at e
    simp only [hk, ↓reduceDIte] at e
    exact Option.some.inj e
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  rw [List.getD_eq_getElem _ _ (by omega : k < ps.length)]
  show fpV 6 4 _ (kv M ps[k]) =
    (Whir.fpolyE 6 4 (sc.map (ev2 M)) Whir.lane0).eval (Whir.domE h hh (p ⟨k, hk⟩))
  rw [domE_apply, ← hpk, ofBits_kToNat, eval_fpolyE]

end Lvm6.QC

end ScopeTerminalPolynomial

section ScopeSmallCapsPow


set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.Replay Lvm6 Lvm6.Q Multiproof.Plan

def powOffsets (e : PE6 × Nat) (ends : Nat × Nat) : Bool :=
  match e.1.k with
  | .fs _ _ => decide (toSigned e.2 = e.2 ∧ ends.1 = ends.2)
  | _ => true

noncomputable def powAddressesAgree : Bool :=
  (List.zipWith powOffsets planP17.zipIdx ((offsL planP17 1).zip (offsL signedPlan 1))).all id

theorem powAddressesChecked : powAddressesAgree = true := by
  decide +kernel

theorem signedPowAddress {i st grind : Nat} (hi : i < planP17.length)
    (hk : (planP17.getD i default).k = .fs st grind) :
    toSigned i = i ∧ ansLane6 planP17 i = ansLane6 signedPlan i := by
  have hs : i < signedPlan.length := by rwa [signedCount, ← rawCount]
  have offsets_len (p : List PE6) (acc : Nat) : (offsL p acc).length = p.length+1 := by
    induction p generalizing acc with
    | nil => rfl
    | cons e es ih => simp [offsL, ih]
  have h₁ : i < (offsL planP17 1).length := by rw [offsets_len]; omega
  have h₂ : i < (offsL signedPlan 1).length := by rw [offsets_len]; omega
  have get : (planP17.zipIdx)[i]? = some (planP17.getD i default, i) := by
    rw [List.getElem?_zipIdx]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  let a := (offsL planP17 1)[i]'h₁
  let b := (offsL signedPlan 1)[i]'h₂
  have zipped : (List.zipWith powOffsets planP17.zipIdx
      ((offsL planP17 1).zip (offsL signedPlan 1)))[i]? =
      some (powOffsets (planP17.getD i default, i) (a,b)) := by
    rw [List.getElem?_zipWith, get]
    have hz : ((offsL planP17 1).zip (offsL signedPlan 1))[i]? = some (a,b) :=
      List.getElem?_zip_eq_some.mpr ⟨by simp [a, List.getElem?_eq_getElem h₁],
        by simp [b, List.getElem?_eq_getElem h₂]⟩
    simp [hz]
  have hmem := List.mem_of_getElem? zipped
  have check := (List.all_eq_true.mp powAddressesChecked) _ hmem
  simp only [id, powOffsets, hk, decide_eq_true_eq] at check
  have sameEntry := (signedSameEntry i hi).2
  rw [check.1] at sameEntry
  have ha : eLane6 planP17 i = eLane6 signedPlan i := by
    rw [← eLaneF_eq, ← eLaneF_eq]
    simp only [eLaneF, Nat.min_eq_left hi.le, Nat.min_eq_left hs.le,
      Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_eq_getElem h₁,
      List.getElem?_eq_getElem h₂, Option.getD_some]
    exact congrArg (· / 8) check.2
  exact ⟨check.1, by simp only [ansLane6, ha, sameEntry]⟩

theorem signedAnswer (ws : List Word) {i : Nat} (hi : i < planP17.length) :
    aOf (semanticTrace ws) i = aOf (physicalTrace ws) (toSigned i) := by
  have hc : i < (semanticTrace ws).length := by simpa [semanticTrace] using hi
  have hp : toSigned i < (physicalTrace ws).length := by
    simpa only [physicalTrace, decode6_length] using (signedSameEntry i hi).1
  have get (tr : Trace) (j : Nat) (h : j < tr.length) :
      tr.getD j dflt = tr.getD j default := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  unfold aOf
  rw [get _ _ hc, get _ _ hp]
  unfold semanticTrace
  rw [toCanonical_at _ _ _ hi]
  rfl

end Multiproof.SmallCaps

end ScopeSmallCapsPow

section ScopeLvm6NodeWire
-- New for lvm6 (WP NODE3). The wiring bridge (NODE §7 (ii)): the typed relation `TGoodE` of an instance whose
-- program is a gadget's (`toProgramF`) gives that gadget's segments and assertions at the program's first
-- pointer, so every `HsA` conclusion of the gadget holds on the memory read off the candidate's words.




/-!
# `TGoodE ⟹ SegsHold ∧ SegsAssert` (WP NODE3, item 5)

* **`segs_of_tgoodE`**: for `Ti.Q = toProgramF nK nE m`, with the program and twin checks (`wf`, `twinsOk`), no
  `E3` row (`NoE3`), the instance check `Ti.Ok` and the mini-bus obligation `ReaddOk`, the first conjunct of
  `TGoodE` (the relation at `E2`) gives `SegsHold` and `SegsAssert` of `m`'s segments at `⟨nK, nE⟩` on
  `memOf Ti.lay (Ti.zOf …)`. Season 1's `holds_of_wiringT` (through `wiringRelE_iff`), then
  `toProgram_holds`/`toProgram_asserts`.
* **`hsA_of_tgoodE`**: an `HsA` fact of `m` (in the program's context) holds of `m`'s output there.
* **`hsA_first_of_tgoodE`**: for a program that runs `m` first (`m >>= f`), an `HsA` fact of `m` holds of some
  output; with `node6E_har` this gives the tree, sponge, link and typed conclusions on the deployed program.

The static facts (`wf`, `twinsOk`, `NoE3`, `Ti.Ok`) are the guard's (`staticOk6`); `ReaddOk` is the mini-bus's.
-/

set_option autoImplicit false

namespace Lvm6.Node

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Typed Lvm.Har Lvm.E2V Lvm.Q2 LeanVM.Protocol
open Lvm6.Ty (TInst6 TGoodE WiringRelE NoE3 wiringRelE_iff)
open Lvm6.QK
open Lvm6.QD

/-- The memory a candidate pair's words define (`memOf` of `zOf`). -/
noncomputable def memTi (Ti : TInst6) (L : Lvm.M3.Lay) (pw : ℕ → FK) (p : Column L.nuMain × Column L.nuRec) : Mem :=
  memOf Ti.lay (Ti.zOf L pw p.1 p.2)

/-- **The wiring bridge**: the typed relation gives the gadget's segments and assertions. -/
theorem segs_of_tgoodE {α : Type} (m : BM α) (nK nE : ℕ) (Ti : TInst6) (L : Lvm.M3.Lay)
    (pw : ℕ → FK) (p : Column L.nuMain × Column L.nuRec)
    (hQ : Ti.Q = Lvm.VF.toProgramF nK nE m) (hwf : Ti.Q.wf = true) (htw : Ti.Q.twinsOk = true)
    (hE3 : NoE3 Ti.Q Ti.lay) (hok : Ti.Ok) (hrd : ReaddOk Ti.Q (memTi Ti L pw p))
    (hg : TGoodE Ti L pw p) :
    SegsHold (ctxOf Ti.Q) (memTi Ti L pw p) ⟨nK, nE⟩ (m ⟨nK, nE⟩).2 ∧
      SegsAssert (memTi Ti L pw p) ⟨nK, nE⟩ (m ⟨nK, nE⟩).2 := by
  have hone : Ti.zOf L pw p.1 p.2 Ti.lay.one = 1 := by
    unfold TInst6.zOf
    rw [hok.2]
  have hT := (wiringRelE_iff hok.1 hE3).mp hg
  obtain ⟨hH, hA⟩ := holds_of_wiringT Ti.Q Ti.lay _ hwf htw hok.1 hone hT hrd
  have hQ' : Ti.Q = toProgram nK nE m := by rw [hQ, Lvm.VF.toProgramF_eq]
  rw [hQ'] at hH hA ⊢
  exact ⟨(toProgram_holds nK nE m _).mp hH, (toProgram_asserts nK nE m _).mp hA⟩

/-- **An `HsA` fact of the program's gadget holds** on a good pair's memory. -/
theorem hsA_of_tgoodE {α : Type} (m : BM α) (nK nE : ℕ) (Ti : TInst6) (L : Lvm.M3.Lay)
    (pw : ℕ → FK) (p : Column L.nuMain × Column L.nuRec)
    (hQ : Ti.Q = Lvm.VF.toProgramF nK nE m) (hwf : Ti.Q.wf = true) (htw : Ti.Q.twinsOk = true)
    (hE3 : NoE3 Ti.Q Ti.lay) (hok : Ti.Ok) (hrd : ReaddOk Ti.Q (memTi Ti L pw p))
    (hg : TGoodE Ti L pw p) {P : α → Prop} (h : HsA (ctxOf Ti.Q) (memTi Ti L pw p) m P) :
    P (m ⟨nK, nE⟩).1 := by
  obtain ⟨hH, hA⟩ := segs_of_tgoodE m nK nE Ti L pw p hQ hwf htw hE3 hok hrd hg
  exact h _ hH hA

/-- An `HsA` fact of the first part of a composed gadget. -/
theorem hsA_bind_fst {c : Ctx} {M : Mem} {α β : Type} {m : BM α} {f : α → BM β} {P : α → Prop}
    (h : HsA c M m P) : HsA c M (m >>= f) fun _ ↦ ∃ a, P a := by
  refine hsA_bind h fun a ha ↦ ?_
  intro _ _ _
  exact ⟨a, ha⟩

/-- **The first part of the program**: an `HsA` fact of `m` holds of some output when `Ti.Q` runs `m >>= f`. -/
theorem hsA_first_of_tgoodE {α β : Type} (m : BM α) (f : α → BM β) (nK nE : ℕ) (Ti : TInst6) (L : Lvm.M3.Lay)
    (pw : ℕ → FK) (p : Column L.nuMain × Column L.nuRec)
    (hQ : Ti.Q = Lvm.VF.toProgramF nK nE (m >>= f)) (hwf : Ti.Q.wf = true) (htw : Ti.Q.twinsOk = true)
    (hE3 : NoE3 Ti.Q Ti.lay) (hok : Ti.Ok) (hrd : ReaddOk Ti.Q (memTi Ti L pw p))
    (hg : TGoodE Ti L pw p) {P : α → Prop} (h : HsA (ctxOf Ti.Q) (memTi Ti L pw p) m P) : ∃ a, P a :=
  hsA_of_tgoodE (m >>= f) nK nE Ti L pw p hQ hwf htw hE3 hok hrd hg (P := fun _ ↦ ∃ a, P a) (hsA_bind_fst h)

end Lvm6.Node

end ScopeLvm6NodeWire
