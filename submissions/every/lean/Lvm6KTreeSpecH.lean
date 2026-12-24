-- New for every H(0) (Δ6 step 2): S5 discharged: T2 `treeSpec` for the H(0) tree batch `treeProgH`
-- (`TreeSpecStmtH κ`, `5 ≤ κ ≤ 26`) and its bridge to WP S (`TreeBridgeStmtH`, `Stmt.treeSpec treeProgS6H`).
import Lvm6KLayerSpecH
import Lvm6KTreeSpec
import Lvm6StmtQH

/-!
# T2 at H(0): `treeSpecH`, `tree_bridgeH`

`treeProgH` is `treeProg` with `kHead6H` (the tree's layers `treeLayersH`: layer 0 `layer6K`, then 23 `layer6H`);
everything else (`δ`, `ρ`, `D`, `u`, `o`, the input end `treeEnd6`) is the leader's, so the leader's proof carries
over with the head replaced:

* **`headSpecH`**: `headSpec` for `kHead6H` (the lane group, then `treeLayersSpecH`);
* **`treeSpecWH`**, **`treeSpecH : TreeSpecStmtH κ`** (`5 ≤ κ ≤ 26`): `treeSpecW`, `treeSpec` with `headSpecH`;
* **`tree_bridgeH : TreeBridgeStmtH`**: `TreeSpecStmtH` on `5 ≤ κ ≤ 26` gives `Stmt.treeSpec treeProgS6H`
  (`treeSpecS`'s argument under `treeProgS6H`'s two guards); **`treeSpecS6H`**: the two together.

`treeProgS6H`'s outer guard `TreeShapeOK` (which pins `posRounds = 11`) is only split on: off it the phase
rejects. No step reads `posRounds` (the H(0) layers' six `z` and three slot rounds are `layer6ShH`'s constants).
-/

set_option autoImplicit false

namespace Lvm6.K

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (Shape statesOfS)
open Lvm.E2V Lvm6.KPack
open Lvm.ASM (εS)
open RecursionFast
open scoped ENNReal

variable {β : Type} {C : List Ev → Set β} [Finite β]

open Classical in
/-- **The H(0) tree head (`kHead6H (P + 5)`)**: from doom of `outClaimsTrue4 ∧ R` to `HeadPost` (`headSpec`'s
statement, the layers `treeLayersH`). -/
noncomputable def headSpecH (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (I : β → ℕ → KeccakState) (P : ℕ)
    {inst output : List E2} (hi : inst.length = P + 5) (ho : output.length = 25) {T : ℝ≥0∞}
    (hT : errG gC2 2 + T ≤ εS) :
    Spec (kHead6H (P + 5) inst output)
      (Doomed C (fun q ↦ outClaimsTrue4 (P + 5) (I q) inst output ∧ R q))
      (HeadPost (C := C) P I R) εS 0 T :=
  let δ : β → ℕ → E2 := fun q ↦ startDelta4 (P + 5) (I q) inst output
  ((gPointSpec (T := 0) hst hcard (g := gSeg) (by norm_num) 4 (ZeroAliveTakeF δ R 2) (errG 0 1)
      (fun acc q hq ↦ zeroAliveTakeG_escape (g := 0) (by norm_num) δ R 2 acc q hq)
      εS_lt_one (grp_le (by unfold grpEps epsS; norm_num))).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨_, hz, hR⟩ ↦ ⟨claims_of_zeroOn4 (P + 5) (I q) inst output hz, hR⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun lanes ↦
  if hl : lanes.length = 5 then
    have ha : (lanes.take 2).length = 2 := by simp [hl]
    ((treeLayersSpecH (T := T) hst hcard R I P (firstClaimT inst (lanes.take 2 ++ [0, 0, 0]) output)
        (firstClaimT_shape hi)
        (fun j hj ↦ by rw [firstClaimT_weightsK]; exact firstWeightsF_lanePt2 ha.le j hj) hT).mono
      (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hct, hR⟩ ↦ ⟨ha.le, zeroOn_of_firstT4 P (I q) hi ha ho hct, hR⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun claim ↦
    (Spec.ret (Post := HeadPost (C := C) P I R) (⟨lanes, claim⟩ : TreeHeadOut)).mono
      (fun _ hd ↦ ⟨hl, hd.1, hd.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hl hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-- `treeProgH (P + 5)` with the arithmetic done (proof helper). -/
def treeProgFlatH (P : ℕ) : VerifierProgram TreeOut :=
  kReads (3 + 1) >>= fun δ ↦
  gPoint gRho (P + 3) >>= fun ρ ↦
  e2Reads (7 + 1) >>= fun dd ↦
  e2Sample gU >>= fun u ↦
  e2Reads (20 + 1) >>= fun o' ↦
  kHead6H (P + 5) (u :: ρ) (oLow u dd ++ o') >>= fun hd ↦
  treeEnd6 (P + 5) hd.claim >>= fun en ↦
  pure ⟨δ, ρ, dd, u, oLow u dd ++ o', hd, en⟩

theorem treeProgH_flat (P : ℕ) : treeProgH (P + 5) = treeProgFlatH P := by
  simp only [treeProgH, treeProgFlatH, show P + 5 - 2 = P + 3 by omega]

open Classical in
/-- **T2 at H(0), `2^(P + 5)` rows** (`treeSpecW` with `headSpecH`). -/
noncomputable def treeSpecWH (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1) (stk : β → Stack)
    (h : Digest) (R : β → Prop) {T : ℝ≥0∞} (hT : T ≤ εS) (P : ℕ) (h21 : P ≤ 21) :
    Spec (treeProgH (P + 5)) (Doomed C (fun q ↦ TreeOkG (P + 5) (stk q) h ∧ R q))
      (fun out hist ↦ TreeShape (P + 5) out ∧
        Doomed C (fun q ↦ TreeClaims (P + 5) (stk q) h out ∧ R q) hist) εS 0 T :=
  Spec.congr (treeProgH_flat P).symm <|
  ((kReadsSpec (T := 0) hst (fun q ↦ TreeOkG (P + 5) (stk q) h ∧ R q) zero_le 3).mono
    (fun _ h' ↦ h') (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun δ ↦
  if hδ : δ.length = 3 + 1 then
  ((gPointSpec (T := 0) hst hcard (g := gRho) (by norm_num) (P + 3)
      (AliveR (P + 5) stk h R δ) (errG 0 1)
      (fun acc q hq ↦ aliveR_escape (N := P + 4) stk h R δ acc q hq)
      εS_lt_one (grp_le (grp_rho (by omega)))).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ha ↦ treeOkG_of_aliveR (N := P + 4) ha)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun ρ ↦
  if hρ : ρ.length = P + 4 then
  ((e2ReadsSpec (T := 0) hst (fun q ↦ AliveR (P + 5) stk h R δ ρ q) zero_le 7).mono
    (fun _ hd ↦ hd.2) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun dd ↦
  if hdd : dd.length = 7 + 1 then
  ((doomE2SampleSpec (T := 0) hst hcard (g := gU) (fun q ↦ AliveR (P + 5) stk h R δ ρ q)
      (fun u q ↦ AliveU (P + 5) stk h R δ ρ dd u q) (errG gU 1)
      (fun q hq ↦ aliveU_escape (N := P + 4) (by norm_num) stk h R δ hρ dd q hq) errG_c1).mono
    (fun _ hd ↦ hd.2) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun u ↦
  ((e2ReadsSpec (T := 0) hst (fun q ↦ AliveU (P + 5) stk h R δ ρ dd u q) zero_le 20).mono
    (fun _ h' ↦ h') (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun o' ↦
  if ho' : o'.length = 20 + 1 then
  let R' : β → Prop := fun q ↦ WireOk (P + 5) (stk q) δ ρ dd ∧ RootOk (P + 5) (stk q) h ∧ R q
  ((headSpecH (T := 0) hst hcard R' (fun q ↦ inTree (P + 5) (stk q)) P
      (inst := u :: ρ) (output := oLow u dd ++ o')
      (by simp [hρ]) (by simp [oLow, ho']) errG_c2').mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hout, hW, hroot, hR⟩ ↦
      ⟨hW, hroot, fun m hm ↦ by
        have := hout m hm
        rw [oLow_append_getD u dd o' hm] at this
        exact this, hR⟩)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun hd ↦
  if hhd : hd.lanes.length = 5 ∧ ClaimShapeF P hd.claim then
  ((treeEndSpec hst hcard R' stk P hd.claim hhd.2 hT).mono
    (fun _ hd' ↦ Doomed.mono hd'.2.2 fun q ⟨hct, hR'⟩ ↦ ⟨hct, hR'⟩)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun en ↦
  (Spec.ret (Post := fun out hist ↦ TreeShape (P + 5) out ∧
      Doomed C (fun q ↦ TreeClaims (P + 5) (stk q) h out ∧ R q) hist)
    (⟨δ, ρ, dd, u, oLow u dd ++ o', hd, en⟩ : TreeOut)).mono
    (fun _ hd' ↦ ⟨⟨hδ, by simp [hρ], hdd, by simp [oLow, ho'], hhd.1, by simpa using hhd.2, hd'.1,
        hd'.2.1, hd'.2.2.1⟩,
      Doomed.mono hd'.2.2.2 fun q ⟨⟨hcols, hsl⟩, hR⟩ ↦ by
        obtain ⟨hW, hroot⟩ := treeCols_inv (N := P + 4) (out := ⟨δ, ρ, dd, u, oLow u dd ++ o', hd, en⟩) hcols
        exact ⟨hsl, hW, hroot, hR⟩⟩)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd' ↦ hhd ⟨hd'.1, hd'.2.1⟩) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd' ↦ ho' hd'.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd' ↦ hdd hd'.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd' ↦ hρ (hd'.1.trans (by omega))) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd' ↦ hδ hd'.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl

/-- **S5, T2 at H(0)**: `TreeSpecStmtH κ` for `5 ≤ κ ≤ 26` (`P17H`: `κ = 18`). -/
theorem treeSpecH (κ : ℕ) (h5 : 5 ≤ κ) (h26 : κ ≤ 26) : TreeSpecStmtH κ := by
  intro β _ C hst hcard stk h R T hT
  obtain ⟨P, rfl⟩ : ∃ P, κ = P + 5 := ⟨κ - 5, by omega⟩
  exact ⟨treeSpecWH hst hcard stk h R hT P (by omega)⟩

/-- **S5, the bridge at H(0)**: `TreeSpecStmtH` on `5 ≤ κ ≤ 26` gives `Stmt.treeSpec treeProgS6H`. Off
`treeProgS6H`'s guards (`TreeShapeOK`, `M = logN + 5 ∧ 4 ≤ logN ≤ 25`) the phase rejects. -/
theorem tree_bridgeH : TreeBridgeStmtH := by
  intro H sh x
  by_cases ht : TreeShapeOK sh
  · by_cases hs : sh.M = sh.logN + 5 ∧ 4 ≤ sh.logN ∧ sh.logN ≤ 25
    · simp only [treeProgS6H, ite_eq_left ht, ite_eq_left hs]
      have hμ : sh.M = sh.logN + 1 + 4 := by omega
      refine doomSpec_of fun {β} _ C hst hcard stk R ↦ ?_
      obtain ⟨S⟩ := H (sh.logN + 1) (by omega) (by omega) C hst hcard stk x.h R 0 zero_le
      refine ⟨(S.mono (fun _ hd ↦ Doomed.mono hd fun q ⟨hq, hR⟩ ↦
        ⟨treeOkG_treeOkAt sh.logN (stk q) x.h hq, hR⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind'
          fun out ↦ (Spec.ret (Post := fun o hist ↦
            Doomed C (fun q ↦ o.Holds sh.M (stk q) ∧ R q) hist) (toS (sh.logN + 1) x.h out)).mono
        (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hh, hR⟩ ↦
          ⟨treeClaims_of_holds (by omega) hd.1 x.h (stk q) (hμ ▸ hh), hR⟩)
        (fun _ _ h ↦ h) le_rfl le_rfl le_rfl⟩
    · simp only [treeProgS6H, ite_eq_left ht, ite_eq_right hs]
      intro C R G _ _
      exact ⟨Spec.fail⟩
  · simp only [treeProgS6H, ite_eq_right ht]
    intro C R G _ _
    exact ⟨Spec.fail⟩

/-- **T2 for `prog6H`'s tree phase**: `Stmt.treeSpec treeProgS6H` (S5's two statements together). -/
theorem treeSpecS6H : Stmt.treeSpec treeProgS6H := tree_bridgeH fun κ h5 h26 ↦ treeSpecH κ h5 h26

end Lvm6.K
