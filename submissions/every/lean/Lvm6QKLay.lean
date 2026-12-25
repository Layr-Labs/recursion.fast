-- New for lvm6 (WP CB-L). One normalized zero-RMFE Keccak GKR layer in the node circuit
-- (FORMAT6 §6.2 row 8, K0's `layer6`) as a straight-line `BM` gadget, its HAR
-- (`LayerHarStmt layer6G`), the 12 layers chained (`layers6G`), and the multi-segment
-- (`D = 3, S = 8`, zero-RMFE) sponge layers (`layer6MultiG`, `layers6MultiG`).
import Lvm6QKLayKit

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

/-- K1b: **`layer6K` on the stream** (`16:1` RMFE `Shape.tape`), from the two checks and two sumchecks. -/
theorem runs_layer6K (M : Mem) (κ step q : ℕ) (cl : KClaim E2)
    (hA : projectedF cl (scal M q 47) + iotaSF Shape.tape κ step cl * sumF cl.mu = cl.value)
    (v1 : E2) (pt' : List E2)
    (hpack : Runs M (layItems (rep (κ - 4) (rnd 2 2)) (lB q))
      (packRoundsN gC3 cl.point (polyEvalF (scal M q 47) (ev2 M (ld2 (lA q + 1)))))
      (fun res ↦ res.1 = v1 ∧ res.2 = pt'))
    (lpv : List E2) (fin : E2)
    (hsc : Runs M (layItems (rep 11 (rnd 3 2)) (lC κ q)) (sumcheckVacE2 gC3 v1 4 8 3)
      (fun res ↦ res.1 = lpv ∧ res.2 = fin))
    (hB : dotF ((eqKernelF lpv).take LeanVM.Protocol.Verifier.keccakBits) cl.weights *
      (sumF (instWeightsF (ev2 M (ld2 (lA q + 1)))) * ev2 M (ld2 (lD κ q)) +
        (sumF (instWeightsF (ev2 M (ld2 (lA q + 1)))) + ev2 M (ld2 (lD κ q + 2))) *
          ev2 M (ld2 (lD κ q + 4))) = fin) :
    Runs M (layItems (P18.layerTape κ) q) (layer6K κ step cl) (fun cl' ↦ cl' =
      ⟨ev2 M (ld2 (lD κ q)) + ev2 M (ld2 (lE κ q + 1)) * (ev2 M (ld2 (lD κ q + 2)) +
        ev2 M (ld2 (lE κ q + 1)) * ev2 M (ld2 (lD κ q + 4))), instWeightsF (ev2 M (ld2 (lA q + 1))),
        pt', linearTransposeF (batchWF lpv (ev2 M (ld2 (lE κ q + 1))))⟩) := by
  rw [lay_layer]
  simp only [layItems_append]
  unfold layer6K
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

/-! ## K1b: vacuous rounds of count 4 (the tree's layer 0, position rounds 9–11) -/

/-- K1b: a vacuous plain round of count 4 at lane `q`: `sc4Round`'s five rows with the challenge read as `z` and the
last row's `c₀` as the round's claim (`nc = t'·z + claim`, the claim itself when `z = 0`). -/
def sc4VacRound (q : ℕ) (z claim : C2) : BM (C2 × C2) :=
  let c2 := ld2 (q + 2)
  let c3 := ld2 (q + 4)
  g2Add claim c2 >>= fun s ↦ g2Add s c3 >>= fun c1 ↦ g2Mul c3 z c2 >>= fun t ↦
    g2Mul t z c1 >>= fun t' ↦ g2Mul t' z claim >>= fun nc ↦ pure (z, nc)

/-- K1b: `R` vacuous rounds of count 4 from lane `q` (16 lanes apart, as `sc4`). -/
def sc4Vac (z : C2) : ℕ → ℕ → C2 → BM (List C2 × C2)
  | 0, _, claim => pure ([], claim)
  | R + 1, q, claim => sc4VacRound q z claim >>= fun rc ↦ sc4Vac z R (q + 16) rc.2 >>= fun res ↦
    pure (rc.1 :: res.1, res.2)

/-- K1b: `k` plain rounds of count 4 (`sc4`), then `m` vacuous ones (`sc4Vac`): `sumcheckVacE2`'s gadget. -/
def sc4K (z : C2) (k m q : ℕ) (claim : C2) : BM (List C2 × C2) :=
  sc4 k q claim >>= fun la ↦ sc4Vac z m (q + 16 * k) la.2 >>= fun lb ↦ pure (la.1 ++ lb.1, lb.2)

theorem rep_addK (k m : ℕ) (l : List Lvm6.Item) : rep (k + m) l = rep k l ++ rep m l := by
  simp only [rep, List.replicate_add, List.flatten_append]

theorem layEnd_rep3K (g : ℕ) : ∀ (n a : ℕ), layEnd (rep n (rnd 3 g)) a = a + 16 * n
  | 0, a => rfl
  | n + 1, a => by
    rw [rep_succ, layEnd_append, layEnd_rep3K g n]
    simp only [rnd, layEnd]; ring

theorem hs_sc4VacRound {z : C2} (hz : z.val M = 0) (q : ℕ) (claim : C2) :
    Hs c M (sc4VacRound q z claim) (fun rc ↦ rc.1 = z ∧ ev2 M rc.2 = ev2 M claim) :=
  hs_bind (hs_g2Add _ _) fun _ _ ↦ hs_bind (hs_g2Add _ _) fun _ _ ↦
    hs_bind (hs_g2Mul _ _ _) fun _ _ ↦ hs_bind (hs_g2Mul _ _ _) fun _ _ ↦
      hs_bind (hs_g2Mul _ _ _) fun _ hnc ↦ hs_pure ⟨rfl, by
        rw [ev2_mul hnc, ev2_zero hz, mul_zero, zero_add]⟩

theorem hs_sc4Vac_pt {z : C2} (hz : z.val M = 0) : ∀ (R q : ℕ) (claim : C2),
    Hs c M (sc4Vac z R q claim) fun o ↦ o.1 = List.replicate R z
  | 0, _, _ => hs_pure rfl
  | R + 1, q, claim => hs_bind (hs_sc4VacRound hz q claim) fun rc hrc ↦
      hs_bind (hs_sc4Vac_pt hz R (q + 16) rc.2) fun res hres ↦ hs_pure (by
        show rc.1 :: res.1 = z :: List.replicate R z
        rw [hrc.1, hres])

/-- **`sc4Vac` re-executes the vacuous rounds of count 4.** -/
theorem sc4Vac_runs (g : ℕ) (hg : g ≤ 64) {z : C2} (hz : z.val M = 0) : ∀ (R q : ℕ) (claim : C2),
    Hs c M (sc4Vac z R q claim) fun o ↦
      Runs M (layItems (rep R (rnd 3 g)) q) (vacRoundsE2 g (ev2 M claim) 4 R)
        (fun res ↦ res.1 = o.1.map (ev2 M) ∧ res.2 = ev2 M o.2)
  | 0, _, _ => hs_pure (runs_pure ⟨rfl, rfl⟩)
  | R + 1, q, claim => by
    refine hs_bind (hs_sc4VacRound hz q claim) fun rc ⟨h1, h2⟩ ↦
      hs_bind (sc4Vac_runs g hg hz R (q + 16) rc.2) fun res hres ↦ hs_pure ?_
    rw [lay_rnd3']
    rw [h2] at hres
    have e : vacRoundsE2 g (ev2 M claim) 4 (R + 1) =
        ((roundPolyE2 4 (ev2 M claim) none >>= fun msg ↦ e2Sample g >>= fun ch ↦ pure (msg, ch)) >>=
          fun _ ↦ vacRoundsE2 g (ev2 M claim) 4 R >>= fun r ↦ pure ((0 : E2) :: r.1, r.2)) := by
      simp only [vacRoundsE2, bind_assoc, pure_bind]
    rw [e]
    refine runs_bind' (l₂ := layItems (rep R (rnd 3 g)) (q + 16)) rfl (runs_plain4 g hg q _) fun _ _ ↦ ?_
    refine runs_bind' (l₂ := []) (List.append_nil _).symm hres fun r hr ↦ runs_pure ?_
    show (0 : E2) :: r.1 = (rc.1 :: res.1).map (ev2 M) ∧ r.2 = ev2 M res.2
    rw [hr.1, hr.2, h1, List.map_cons, ev2_zero hz]
    exact ⟨rfl, rfl⟩

/-- **`sc4K` re-executes `sumcheckVacE2` at count 4**; its point has `k + m` cells. -/
theorem sc4K_runs (g : ℕ) (hg : g ≤ 64) {z : C2} (hz : z.val M = 0) (k m q : ℕ) (claim : C2) :
    Hs c M (sc4K z k m q claim) fun o ↦
      Runs M (layItems (rep (k + m) (rnd 3 g)) q) (sumcheckVacE2 g (ev2 M claim) 4 k m)
        (fun res ↦ res.1 = o.1.map (ev2 M) ∧ res.2 = ev2 M o.2) ∧ o.1.length = k + m := by
  unfold sc4K
  refine hs_bind (hs_and (sc4_runs g hg k q claim) (hs_sc4_len k q claim)) fun la ⟨hla, hlal⟩ ↦
    hs_bind (hs_and (sc4Vac_runs g hg hz m (q + 16 * k) la.2) (hs_sc4Vac_pt hz m _ la.2))
      fun lb ⟨hlb, hlbp⟩ ↦ hs_pure ⟨?_, ?_⟩
  · rw [rep_addK, layItems_append, layEnd_rep3K]
    unfold sumcheckVacE2
    refine runs_bind hla fun a ha ↦ ?_
    rw [ha.2]
    refine runs_bind' (l₂ := []) (List.append_nil _).symm hlb fun b hb ↦ runs_pure ⟨?_, hb.2⟩
    show a.1 ++ b.1 = (la.1 ++ lb.1).map (ev2 M)
    rw [ha.1, hb.1, List.map_append]
  · show (la.1 ++ lb.1).length = k + m
    rw [List.length_append, hlal, hlbp, List.length_replicate]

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

/-- K1b: **the tree's layer 0** (`layBody` with position rounds 9–11 vacuous, `sc4K z 8 3`; the local point
passed on is `(ℓ₀, …, ℓ₇, z, z, z)`): the zero-midstate `16:1` RMFE layer on a claim** whose iota weights are `fs` and final-check weight is `dotG`. -/
def layBodyK (κ step q : ℕ) (claim : ClaimC) (gate : Cell) (z one : C2) (fs : List C2)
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
  sc4K z 8 3 (lC κ q) vp.1 >>= fun lc ↦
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

/-- K1b: **`layBodyK` re-executes `layer6K`**, both checks included. -/
theorem layBodyK_har (κ : ℕ) (step : ℕ) (hstep : step < 24) (q : ℕ) (claim : ClaimC)
    (gate : Cell) (hg : gate.val M = 1) (hpt : claim.point.length = κ - 4) (cl : KClaim E2)
    (hrep : ClaimRep M claim cl) {z one : C2} (hz : z.val M = 0) (hone : one.val M = 1) (fs : List C2)
    (hfs : fs.map (ev2 M) = (List.range 7).map fun i ↦ cl.weights.getD (iotaPos i) 0)
    (dotG : List C2 → BM C2)
    (hdot : ∀ lp : List C2, lp.length = 11 → Hs c M (dotG lp) fun d ↦
      ev2 M d = dotF ((eqKernelF (lp.map (ev2 M))).take LeanVM.Protocol.Verifier.keccakBits) cl.weights) :
    HsA c M (layBodyK κ step q claim gate z one fs dotG) fun o ↦
      Runs M (layItems (P18.layerTape κ) q) (layer6K κ step cl)
        (fun cl' ↦ ClaimRep M o cl' ∧ o.point.length = κ - 4 ∧ LtS o.w) := by
  obtain ⟨hv, hmu, hpt', -⟩ := hrep
  have hz' := ev2_zero hz
  have hprod : ((List.range 47).map fun k ↦ ld2 (q + 2 * k)).map (ev2 M) = scal M q 47 := by
    rw [List.map_map]
    rfl
  unfold layBodyK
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
  refine hsA_bind (hsA_of_hs (sc4K_runs (c := c) gC3 (by norm_num) hz 8 3 (lC κ q) vp.1))
    fun lc ⟨hlc, hlcl⟩ ↦ ?_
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
  refine runs_mono (runs_layer6K M κ step q cl hA _ _ hvp _ _ hlc hB) fun cl' hcl' ↦ ?_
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
      layBodyK κ step q claim gate z one fs (firstDotG z one B)
  | .lt pos β =>
    if pos.length = 11 then
      g2EqTab z [one] (pos.drop 6) >>= fun eL ↦ laneWG z β eL >>= fun B ↦
      g2EqTab z [one] (pos.take 6) >>= fun A ↦ ltIotaG z B A >>= fun fs ↦
        layBody κ step q claim gate z one fs (ltDotG z one B (pos.take 6))
    else failG claim one gate
  | .ot _ _ => failG claim one gate

/-- **The layer gadget** (`G κ step q claim gate` of `LayerHarStmt`). -/
def layer6G (κ step q : ℕ) (claim : ClaimC) (gate : Cell) : BM ClaimC :=
  g2Zero (ld2 q) >>= fun z ↦ g2One z >>= fun one ↦ layW κ step q claim gate z one claim.w

/-- **The layer gadget re-executes `layer6`** and hands on an `lt` claim with 11 position cells. -/
theorem layer6G_har' (κ : ℕ) (_hκ : 5 ≤ κ) (step : ℕ) (hstep : step < 24) (q : ℕ) (claim : ClaimC)
    (gate : Cell) (hg : gate.val M = 1) (hpt : claim.point.length = κ - 4) (cl : KClaim E2)
    (hrep : ClaimRep M claim cl) (hlt : LtS claim.w) :
    HsA c M (layer6G κ step q claim gate) fun o ↦
      Runs M (layItems (P18.layerTape κ) q) (layer6 κ step cl)
        (fun cl' ↦ ClaimRep M o cl' ∧ o.point.length = κ - 4 ∧ LtS o.w) := by
  unfold layer6G
  refine hsA_bind (hsA_of_hs (hs_g2Zero _)) fun z hz ↦ hsA_bind (hsA_of_hs (hs_g2One z)) fun one hone ↦ ?_
  rw [hz, add_zero] at hone
  have hw := hrep.2.2.2
  cases hcw : claim.w with
  | first rl =>
    obtain ⟨_, _, hl, _⟩ := hlt
    rw [hcw] at hl
    exact WRep.noConfusion hl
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
  | ot a B =>
    obtain ⟨_, _, hl, _⟩ := hlt
    rw [hcw] at hl
    exact WRep.noConfusion hl

/-- K1b: **the tree's layer 0** (a `first` claim) re-executes `layer6K` and hands on an `lt` claim. (`layer6G` on
an `lt` claim: `layer6G_har'`; the frozen `LayerHarStmt layer6G` no longer holds of the `first` branch.) -/
theorem layer6G_harF (κ : ℕ) (step : ℕ) (hstep : step < 24) (q : ℕ) (claim : ClaimC)
    (gate : Cell) (hg : gate.val M = 1) (hpt : claim.point.length = κ - 4) (cl : KClaim E2)
    (hrep : ClaimRep M claim cl) (rl : List C2) (hfirst : claim.w = .first rl) :
    HsA c M (layer6G κ step q claim gate) fun o ↦
      Runs M (layItems (P18.layerTape κ) q) (layer6K κ step cl)
        (fun cl' ↦ ClaimRep M o cl' ∧ o.point.length = κ - 4 ∧ LtS o.w) := by
  unfold layer6G
  refine hsA_bind (hsA_of_hs (hs_g2Zero _)) fun z hz ↦ hsA_bind (hsA_of_hs (hs_g2One z)) fun one hone ↦ ?_
  rw [hz, add_zero] at hone
  have hw := hrep.2.2.2
  simp only [hfirst, wOf] at hw
  simp only [hfirst, layW]
  refine hsA_bind (hsA_of_hs (hs_tab hz hone rl)) fun B hB ↦
    hsA_bind (hsA_of_hs (hs_firstIotaG hz B _ hB)) fun fs hfs ↦ ?_
  refine layBodyK_har κ step hstep q claim gate hg hpt cl hrep hz hone fs ?_ _ fun lp hlp ↦
    hs_mono (hs_firstDotG hz hone B _ hB lp hlp) fun d hd ↦ ?_
  · rw [hfs, ← hw, firstW_eq]
  · rw [hd, ← hw, firstW_eq]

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
      ∀ cl : KClaim E2, ClaimRep M claim cl → LtS claim.w →
        HsA c M (laysG κ steps q claim gate) fun o ↦
          Runs M (layItems (rep steps.length (P18.layerTape κ)) q) (layers6 κ steps cl)
            (fun cl' ↦ ClaimRep M o cl' ∧ o.point.length = κ - 4 ∧ (LtS claim.w ∨ steps ≠ [] → LtS o.w))
  | [], _, _, _, _, _, hpt, _, hrep, _ =>
    hsA_pure (runs_pure ⟨hrep, hpt, fun h ↦ h.elim id fun h' ↦ absurd rfl h'⟩)
  | step :: steps, q, claim, gate, hs, hg, hpt, cl, hrep, hlt => by
    simp only [laysG]
    refine hsA_bind (layer6G_har' κ hκ step (hs step (by simp)) q claim gate hg hpt cl hrep hlt) fun o ho ↦ ?_
    have hrest : HsA c M (laysG κ steps (layEnd (P18.layerTape κ) q) o gate) fun o2 ↦
        ∀ cl', (ClaimRep M o cl' ∧ o.point.length = κ - 4 ∧ LtS o.w) →
          Runs M (layItems (rep steps.length (P18.layerTape κ)) (layEnd (P18.layerTape κ) q))
            (layers6 κ steps cl')
            (fun cl'' ↦ ClaimRep M o2 cl'' ∧ o2.point.length = κ - 4 ∧
              (LtS claim.w ∨ step :: steps ≠ [] → LtS o2.w)) := by
      intro p hh ha cl' ⟨h1, h2, h3⟩
      exact runs_mono (laysG_runs κ hκ steps _ o gate (fun s hs' ↦ hs s (List.mem_cons_of_mem _ hs')) hg h2
        cl' h1 h3 p hh ha) fun _ ⟨r1, r2, r3⟩ ↦ ⟨r1, r2, fun _ ↦ r3 (Or.inl h3)⟩
    refine hsA_mono hrest fun o2 h2 ↦ ?_
    rw [List.length_cons, rep_succ, layItems_append]
    simp only [layers6]
    exact runs_bind ho fun cl' hcl' ↦ h2 cl' hcl'

/-- **The 24 layers on the first claim** (K1b): layer 0 re-executes `layer6K κ 0`, layers 1–23 `layers6 κ
(List.range' 1 23)`; an `lt` claim is handed on. -/
theorem layers6G_runs (κ : ℕ) (hκ : 5 ≤ κ) (q : ℕ) (claim : ClaimC) (gate : Cell) (hg : gate.val M = 1)
    (hpt : claim.point.length = κ - 4) (cl : KClaim E2) (hrep : ClaimRep M claim cl) (rl : List C2)
    (hfirst : claim.w = .first rl) :
    HsA c M (layers6G κ q claim gate) fun o ↦
      Runs M (layItems (rep 24 (P18.layerTape κ)) q)
        (layer6K κ 0 cl >>= fun c0 ↦ layers6 κ (List.range' 1 23) c0)
        (fun cl' ↦ ClaimRep M o cl' ∧ o.point.length = κ - 4 ∧ LtS o.w) := by
  have hr : List.range 24 = 0 :: List.range' 1 23 := by decide
  unfold layers6G
  rw [hr]
  simp only [laysG]
  refine hsA_bind (layer6G_harF κ 0 (by norm_num) q claim gate hg hpt cl hrep rl hfirst) fun o ho ↦ ?_
  have hrest : HsA c M (laysG κ (List.range' 1 23) (layEnd (P18.layerTape κ) q) o gate) fun o2 ↦
      ∀ cl', (ClaimRep M o cl' ∧ o.point.length = κ - 4 ∧ LtS o.w) →
        Runs M (layItems (rep 23 (P18.layerTape κ)) (layEnd (P18.layerTape κ) q))
          (layers6 κ (List.range' 1 23) cl')
          (fun cl'' ↦ ClaimRep M o2 cl'' ∧ o2.point.length = κ - 4 ∧ LtS o2.w) := by
    intro p hh ha cl' ⟨h1, h2, h3⟩
    have hs : ∀ s ∈ List.range' 1 23, s < 24 := fun s hs' ↦ by
      rw [List.mem_range'] at hs'; omega
    exact runs_mono (laysG_runs κ hκ (List.range' 1 23) _ o gate hs hg h2 cl' h1 h3 p hh ha)
      fun _ ⟨r1, r2, r3⟩ ↦ ⟨r1, r2, r3 (Or.inl h3)⟩
  refine hsA_mono hrest fun o2 h2 ↦ ?_
  rw [show (24 : ℕ) = 23 + 1 from rfl, rep_succ, layItems_append]
  exact runs_bind ho fun cl' hcl' ↦ h2 cl' hcl'

/-! ## Multi-segment (`D = 6, S = 4`, zero-RMFE, `κ + 2` eq rounds) layers -/

/-- The first position round of a zero-RMFE multi-segment layer (`κ + 2` eq rounds from `q`). -/
abbrev lCB (κ q : ℕ) : ℕ := layEnd (rep (κ + 2) (rnd 2 2)) q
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
    (hpack : Runs M (layItems (rep (κ + 2) (rnd 2 2)) q)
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
theorem layBodyMulti_har (κ : ℕ) (step : ℕ) (hstep : step < 6) (q : ℕ) (claim : ClaimC)
    (gate : Cell) (hg : gate.val M = 1) (hpt : claim.point.length = κ + 2) (cl : KClaim E2)
    (hrep : ClaimRep M claim cl) {z one : C2} (hz : z.val M = 0) (hone : one.val M = 1) (fs : List C2)
    (hfs : fs.map (ev2 M) = (List.range 7).map fun i ↦ cl.weights.getD (iotaPos i) 0)
    (dotG : List C2 → BM C2)
    (hdot : ∀ lp : List C2, lp.length = 11 → Hs c M (dotG lp) fun d ↦
      ev2 M d = dotF ((eqKernelF (lp.map (ev2 M))).take LeanVM.Protocol.Verifier.keccakBits) cl.weights) :
    HsA c M (layBodyMulti κ step q claim gate z one fs dotG) fun o ↦
      Runs M (layItems (Lvm6.KB.layerItemsB κ) q) (Lvm6.KB.layer6Multi κ step cl)
        (fun cl' ↦ ClaimRep M o cl' ∧ o.point.length = κ + 2 ∧ LtS o.w) := by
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
  refine ⟨⟨?_, rfl, rfl, rfl⟩, by show vp.2.length = κ + 2; rw [hvpl, hpt], lc.1, _, rfl, hlcl⟩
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
  | .ot _ _ => failG claim one gate

/-- **The multi-segment layer gadget** (`G κ step q claim gate` of `LayerMultiHarStmt`). -/
def layer6MultiG (κ step q : ℕ) (claim : ClaimC) (gate : Cell) : BM ClaimC :=
  g2Zero (ld2 q) >>= fun z ↦ g2One z >>= fun one ↦ layWMulti κ step q claim gate z one claim.w

theorem layer6MultiG_har' (κ : ℕ) (_hκ : 5 ≤ κ) (step : ℕ) (hstep : step < 6) (q : ℕ) (claim : ClaimC)
    (gate : Cell) (hg : gate.val M = 1) (hpt : claim.point.length = κ + 2) (cl : KClaim E2)
    (hrep : ClaimRep M claim cl) :
    HsA c M (layer6MultiG κ step q claim gate) fun o ↦
      Runs M (layItems (Lvm6.KB.layerItemsB κ) q) (Lvm6.KB.layer6Multi κ step cl)
        (fun cl' ↦ ClaimRep M o cl' ∧ o.point.length = κ + 2 ∧ LtS o.w) := by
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
  | ot a B =>
    simp only [layWMulti]
    exact hsA_failG hone hg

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

/-- **The 6 multi-segment layers** of a batch (steps `0, …, 5`), lanes from `q`. -/
def layers6MultiG (κ q : ℕ) (claim : ClaimC) (gate : Cell) : BM ClaimC :=
  laysMultiG κ (List.range 6) q claim gate

theorem laysMultiG_runs (κ : ℕ) (hκ : 5 ≤ κ) : ∀ (steps : List ℕ) (q : ℕ) (claim : ClaimC) (gate : Cell),
    (∀ s ∈ steps, s < 6) → gate.val M = 1 → claim.point.length = κ + 2 →
      ∀ cl : KClaim E2, ClaimRep M claim cl →
        HsA c M (laysMultiG κ steps q claim gate) fun o ↦
          Runs M (layItems (rep steps.length (Lvm6.KB.layerItemsB κ)) q)
            (Lvm6.KB.layers6Multi κ steps cl)
            (fun cl' ↦ ClaimRep M o cl' ∧ o.point.length = κ + 2 ∧ (LtS claim.w ∨ steps ≠ [] → LtS o.w))
  | [], _, _, _, _, _, hpt, _, hrep =>
    hsA_pure (runs_pure ⟨hrep, hpt, fun h ↦ h.elim id fun h' ↦ absurd rfl h'⟩)
  | step :: steps, q, claim, gate, hs, hg, hpt, cl, hrep => by
    simp only [laysMultiG]
    refine hsA_bind (layer6MultiG_har' κ hκ step (hs step (by simp)) q claim gate hg hpt cl hrep)
      fun o ho ↦ ?_
    have hrest : HsA c M (laysMultiG κ steps (layEnd (Lvm6.KB.layerItemsB κ) q) o gate) fun o2 ↦
        ∀ cl', (ClaimRep M o cl' ∧ o.point.length = κ + 2 ∧ LtS o.w) →
          Runs M (layItems (rep steps.length (Lvm6.KB.layerItemsB κ)) (layEnd (Lvm6.KB.layerItemsB κ) q))
            (Lvm6.KB.layers6Multi κ steps cl')
            (fun cl'' ↦ ClaimRep M o2 cl'' ∧ o2.point.length = κ + 2 ∧
              (LtS claim.w ∨ step :: steps ≠ [] → LtS o2.w)) := by
      intro p hh ha cl' ⟨h1, h2, h3⟩
      exact runs_mono (laysMultiG_runs κ hκ steps _ o gate (fun s hs' ↦ hs s (List.mem_cons_of_mem _ hs'))
        hg h2 cl' h1 p hh ha) fun _ ⟨r1, r2, r3⟩ ↦ ⟨r1, r2, fun _ ↦ r3 (Or.inl h3)⟩
    refine hsA_mono hrest fun o2 h2 ↦ ?_
    rw [List.length_cons, rep_succ, layItems_append]
    simp only [Lvm6.KB.layers6Multi]
    exact runs_bind ho fun cl' hcl' ↦ h2 cl' hcl'

/-- **The 6 multi-segment layers re-execute `KB.layers6Multi κ (List.range 6)`** and hand on an `lt` claim. -/
theorem layers6MultiG_runs (κ : ℕ) (hκ : 5 ≤ κ) (q : ℕ) (claim : ClaimC) (gate : Cell) (hg : gate.val M = 1)
    (hpt : claim.point.length = κ + 2) (cl : KClaim E2) (hrep : ClaimRep M claim cl) :
    HsA c M (layers6MultiG κ q claim gate) fun o ↦
      Runs M (layItems (rep 6 (Lvm6.KB.layerItemsB κ)) q)
        (Lvm6.KB.layers6Multi κ (List.range 6) cl)
        (fun cl' ↦ ClaimRep M o cl' ∧ o.point.length = κ + 2 ∧ LtS o.w) :=
  hsA_mono (laysMultiG_runs κ hκ (List.range 6) q claim gate (fun _ hs ↦ List.mem_range.mp hs) hg hpt cl hrep)
    fun _ h ↦ runs_mono h fun _ ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3 (Or.inr (by simp))⟩

end Lvm6.QK
