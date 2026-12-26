import Lvm6QDStmt
import Lvm6QKRound
import Lvm6TySpecP
import LvmE2VKS
import LvmE2VWireAlg

section
-- Lvm6QDTy
-- New for lvm6 (WP CD). The typed family's first gadgets with their HARs: the child's zerocheck
-- (`zero6`, CD-1) and A23 with the `accIn` tie (`qacc6`, CD-4), on CB's `Runs` calculus and round
-- gadgets (`Lvm6QKRun`, `Lvm6QKRound`) and season 1's `E2` kit (`LvmE2QWKit`).

/-!
# The zerocheck and A23 in the node circuit (generator and HAR)

Lanes from the lane `a` where the phase's items start (`layItems`, FORMAT6 §4):

* **`zero6 a gate`** (§6.4a rows 1–3): `τ_i` at the answer lanes `a + 1 + 10 i`; the 20
  equality-mode rounds from `a + 200` (`eqRounds6`, CB: `c₀ = claim + τ·(c₁ + c₂)`, from claim
  `0`); `A, B, C` at `a + 480`, `+ 2`, `+ 4`; the assertion `final = A·B + C`.
  **`zero6_har : ZeroHarStmt zero6`**.
* **`qacc6 … a gate`** (§6.4a rows 10–12): `κ` at `a + 1`, `a + 11`; `h` at `a + 20 + 2j`; `t` at
  `a + 109`. Assertions (gated): `h₀ = y_in`; `Σ h_j = Σ_o eq(κ, o)·v_o` (`h(0)`, `h(1)`); the
  child's `accOut` — the line from `accIn.pt` to `κ ‖ r_x ‖ r_y` at `t`, and `h(t)` (Horner) — equal
  to the node's own `accIn` cells (the tie). `Φ_Q` is not in the circuit: the program's third check
  is the promise. **`qacc6_har : AccHarStmt qacc6`**.
-/

set_option autoImplicit false

namespace Lvm6.QD

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm.Typed
open Lvm6 (Item rep rnd)
open Lvm6.QK
open Lvm6.Ty (zeroProgE accProgE lineE hEvalE yOwnE PhiQE phiVarsE selBitsE gTau gZero gKappa gT)
open Lvm6.KPack (packRoundsN sumcheckE2_eq_packRoundsN)

variable {c : Ctx} {M : Mem}

/-! ## Helpers -/

theorem fe2_eq_of_add {x y : FE2} (h : x + y = 0) : x = y := by
  have := congrArg (· + y) h
  simpa [add_assoc, fe2_add_self] using this

theorem ev2_eq_of_add {x y : C2} (h : x.val M + y.val M = 0) : ev2 M x = ev2 M y := by
  simp only [ev2, fe2_eq_of_add h]

theorem ev2_of_zero {z : C2} (h : z.val M = 0) : ev2 M z = 0 := by simp [ev2, h]

theorem map_ev2 (l : List C2) : l.map (ev2 M) = (l.map (C2.val M)).map FE2.toE2 := by
  rw [List.map_map]; rfl

theorem toE2_sum : ∀ l : List FE2, FE2.toE2 l.sum = (l.map FE2.toE2).sum
  | [] => by simp
  | x :: l => by simp [toE2_sum l]

/-- Gated equalities of two lists of `E2` values. -/
def assertEq2s (gate : Cell) : List C2 → List C2 → BM Unit
  | x :: xs, y :: ys => g2Add x y >>= fun d ↦ g2Assert d gate >>= fun _ ↦ assertEq2s gate xs ys
  | _, _ => pure ()

theorem hsA_assertEq2s {gate : Cell} (hg : gate.val M = 1) : ∀ (xs ys : List C2), xs.length = ys.length →
    HsA c M (assertEq2s gate xs ys) (fun _ ↦ xs.map (C2.val M) = ys.map (C2.val M))
  | [], [], _ => hsA_pure rfl
  | x :: xs, y :: ys, h => hsA_bind (hsA_of_hs (hs_g2Add x y)) fun d hd ↦
      hsA_bind (hsA_g2Assert d gate hg) fun _ h0 ↦
        hsA_mono (hsA_assertEq2s hg xs ys (by simpa using h)) fun _ hr ↦ by
          rw [List.map_cons, List.map_cons, hr, fe2_eq_of_add (hd.symm.trans h0)]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-! ## Layouts -/

theorem layEnd_repG (g : ℕ) : ∀ (n a : ℕ), layEnd (rep n [.G g]) a = a + 10 * n
  | 0, a => rfl
  | n + 1, a => by
    rw [rep_succ, layEnd_append, layEnd_repG g n]
    simp only [layEnd]; omega

theorem layEnd_repR2 (g : ℕ) : ∀ (n q : ℕ), layEnd (rep n (rnd 2 g)) q = q + 14 * n
  | 0, q => rfl
  | n + 1, q => by
    rw [rep_succ, layEnd_append, layEnd_repR2 g n]
    simp only [rnd, layEnd]; omega

/-! ## The zerocheck (CD-1) -/

/-- `τ`'s cells: the answers of the 20 ground draws. -/
def tauC (a : ℕ) : List C2 := (List.range xVars).map fun i ↦ ld2 (a + 1 + 10 * i)

/-- The lane of `A` (after `τ` and the rounds). -/
def zAbc (a : ℕ) : ℕ := a + 10 * xVars + 14 * xVars

/-- **The zerocheck gadget**: the rounds from claim `0`, then `final = A·B + C` (gated). -/
def zero6 (a : ℕ) (gate : Cell) : BM ZeroOutC :=
  g2Zero (ld2 a) >>= fun z ↦ eqRounds6 (a + 10 * xVars) z (tauC a) >>= fun rf ↦
    g2Mul (ld2 (zAbc a)) (ld2 (zAbc a + 2)) (ld2 (zAbc a + 4)) >>= fun ab ↦ g2Add rf.1 ab >>= fun d ↦
      g2Assert d gate >>= fun _ ↦ pure ⟨rf.2, [ld2 (zAbc a), ld2 (zAbc a + 2), ld2 (zAbc a + 4)]⟩

theorem gdraws_tauC (a : ℕ) : gdraws M a xVars = (tauC a).map (ev2 M) := by
  rw [tauC, List.map_map]; rfl

/-- **CD-1**: `zero6` re-executes the zerocheck. -/
theorem zero6_har : ZeroHarStmt zero6 := by
  intro a gate c M hg
  refine hsA_bind (hsA_of_hs (hs_g2Zero _)) fun z hz ↦ ?_
  refine hsA_bind (hsA_of_hs (eqRounds6_runs gZero (by norm_num) _ z (tauC a))) fun rf hrf ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun ab hab ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Add _ _)) fun d hd ↦ ?_
  refine hsA_bind (hsA_g2Assert d gate hg) fun _ h0 ↦ hsA_pure ?_
  show Runs M (layItems zeroItems a) zeroProgE _
  have hlen : (tauC a).length = xVars := by simp [tauC]
  rw [ev2_of_zero hz, hlen] at hrf
  have hfin : ev2 M rf.1 = ev2 M (ld2 (zAbc a)) * ev2 M (ld2 (zAbc a + 2)) + ev2 M (ld2 (zAbc a + 4)) := by
    rw [ev2_eq_of_add (hd.symm.trans h0), ev2_mul hab]
  have hlay : layItems zeroItems a = layItems (rep xVars [.G gTau]) a ++
      (layItems (rep xVars (rnd 2 gZero)) (a + 10 * xVars) ++ layItems [.E 3] (zAbc a)) := by
    rw [zeroItems, layItems_append, layItems_append, layEnd_append, layEnd_repG, layEnd_repR2,
      List.append_assoc]; rfl
  unfold zeroProgE
  refine runs_bind' hlay (runs_e2Samples M (by norm_num) xVars a) fun τ hτ ↦ ?_
  subst hτ
  rw [sumcheckE2_eq_packRoundsN, bind_assoc, gdraws_tauC]
  refine runs_bind' rfl hrf fun res hres ↦ ?_
  simp only [pure_bind]
  refine runs_bind' (l₂ := []) rfl (runs_e2Reads M 3 (zAbc a)) fun v hv ↦ ?_
  subst hv
  refine runs_bind' (l₁ := []) (l₂ := []) rfl (runs_require ?_) fun _ _ ↦ runs_pure ?_
  · show res.1 = _
    rw [hres.1, hfin]; rfl
  · refine ⟨hres.2, ?_⟩
    simp [scal, List.range_succ]

/-! ## A23 and the tie (CD-4) -/

/-- `κ`'s cells. -/
def kapC (a : ℕ) : List C2 := [ld2 (a + 1), ld2 (a + 11)]

/-- `h`'s cells (44 scalars). -/
def hC (a : ℕ) : List C2 := (List.range (phiVarsE + 1)).map fun j ↦ ld2 (a + 20 + 2 * j)

/-- `t`'s cell. -/
def tC (a : ℕ) : C2 := ld2 (a + 20 + 2 * (phiVarsE + 1) + 1)

/-- Horner from the last coefficient: `c₀ + t·(c₁ + t·(…))`. -/
def horner6 (z t : C2) : List C2 → BM C2
  | [] => pure z
  | x :: xs => horner6 z t xs >>= fun acc ↦ g2Mul t acc x

/-- `Σ_o eq(κ, o)·v_o` (the `eq` table from `[1]`). -/
def yOwn6 (z o : C2) (κ vs : List C2) : BM C2 := g2EqTab z [o] κ >>= fun tab ↦ g2Dot z (tab.zip vs)

/-- The line from `x` to `b` at `t`, coordinate by coordinate: `x_i + t·(x_i + b_i)`. -/
def line6 (z t : C2) (x b : List C2) : BM (List C2) :=
  mapB (fun i ↦ g2Add (x.getD i z) (b.getD i z) >>= fun d ↦ g2Mul t d (x.getD i z)) (List.range x.length)

/-- **A23 with the tie**: `h₀ = y_in`, `Σ h = y_own(κ)`, the child's `accOut` = the node's
`accIn` cells (`own`, `ownY`); all gated. -/
def qacc6 (_Q : Program) (_lay : Lay) (ain : List C2) (yIn : C2) (rxy vs own : List C2) (ownY : C2)
    (a : ℕ) (gate : Cell) : BM Unit :=
  g2Zero (ld2 a) >>= fun z ↦ g2Const 1 (ld2 a) >>= fun o ↦
    assertEq2s gate [(hC a).getD 0 z] [yIn] >>= fun _ ↦
      g2Sum z (hC a) >>= fun s ↦ yOwn6 z o (kapC a) vs >>= fun y ↦ assertEq2s gate [s] [y] >>= fun _ ↦
        line6 z (tC a) ain (kapC a ++ rxy) >>= fun pts ↦ assertEq2s gate pts own >>= fun _ ↦
          horner6 z (tC a) (hC a) >>= fun hv ↦ assertEq2s gate [hv] [ownY]

theorem hs_horner6 {z t : C2} (hz : z.val M = 0) : ∀ xs : List C2,
    Hs c M (horner6 z t xs) (fun r ↦ ev2 M r = hEvalE (xs.map (ev2 M)) (ev2 M t))
  | [] => hs_pure (by simp [hEvalE, ev2_of_zero hz])
  | x :: xs => hs_bind (hs_horner6 hz xs) fun acc hacc ↦ hs_mono (hs_g2Mul t acc x) fun r hr ↦ by
      rw [ev2_mul hr, hacc, List.map_cons]
      simp only [hEvalE, List.foldr_cons]
      ring

theorem hEvalE_zero (x : E2) (xs : List E2) : hEvalE (x :: xs) 0 = x := by
  simp [hEvalE]

theorem hEvalE_one : ∀ xs : List E2, hEvalE xs 1 = xs.sum
  | [] => rfl
  | x :: xs => by
    have := hEvalE_one xs
    simp only [hEvalE, List.foldr_cons, one_mul, List.sum_cons] at this ⊢
    rw [this]

theorem hs_line6 {z t : C2} (x b : List C2) :
    Hs c M (line6 z t x b) (fun pts ↦ pts.map (C2.val M) = (List.range x.length).map fun i ↦
      t.val M * ((x.getD i z).val M + (b.getD i z).val M) + (x.getD i z).val M) :=
  hs_mapB _ _ (fun i ↦ hs_bind (hs_g2Add _ _) fun d hd ↦ hs_mono (hs_g2Mul _ _ _) fun r hr ↦ by
    rw [hr, hd]) _

theorem lineE_map (z t : C2) (x b : List C2) (hb : x.length = b.length) :
    lineE (x.map (ev2 M)) (b.map (ev2 M)) (ev2 M t) = (List.range x.length).map fun i ↦
      ev2 M (x.getD i z) + ev2 M t * (ev2 M (x.getD i z) + ev2 M (b.getD i z)) := by
  apply List.ext_getElem
  · simp [lineE, hb]
  · intro i h1 h2
    simp only [lineE, List.getElem_zipWith, List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ (by simpa using h2), List.getD_eq_getElem _ _ (by simp at h2; omega)]

theorem kapC_vals (a : ℕ) : gdraws M a 2 = (kapC a).map (ev2 M) := rfl

theorem hC_vals (a : ℕ) : scal M (a + 20) (phiVarsE + 1) = (hC a).map (ev2 M) := by
  rw [hC, List.map_map]; rfl

theorem yOwn_vals {z o : C2} (hz : z.val M = 0) (ho : o.val M = 1) (κ0 κ1 v0 v1 v2 v3 : C2) :
    Hs c M (yOwn6 z o [κ0, κ1] [v0, v1, v2, v3]) (fun y ↦
      ev2 M y = yOwnE ([v0, v1, v2, v3].map (ev2 M)) ([κ0, κ1].map (ev2 M))) :=
  hs_bind (hs_g2EqTab hz [o] [κ0, κ1]) fun tab htab ↦ hs_mono (hs_g2Dot z _) fun y hy ↦ by
    obtain ⟨e0, e1, e2, e3, rfl⟩ : ∃ e0 e1 e2 e3, tab = [e0, e1, e2, e3] := by
      have hl := congrArg List.length htab
      simp only [List.map_cons, List.map_nil, List.foldl, eqStep2, List.length_map, List.length_append,
        List.length_cons, List.length_nil] at hl
      match tab, hl with
      | [e0, e1, e2, e3], _ => exact ⟨e0, e1, e2, e3, rfl⟩
    simp only [List.map_cons, List.map_nil, List.foldl, eqStep2, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.cons.injEq, and_true] at htab
    obtain ⟨h0, h1, h2, h3⟩ := htab
    simp only [List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, hz, add_zero, zero_add] at hy
    simp only [yOwnE, dotF, eqKernelF, List.map_cons, List.map_nil, List.foldl, List.cons_append,
      List.nil_append, List.zipWith_cons_cons, List.zipWith_nil_right, ev2, hy, h0, h1, h2, h3, ho,
      FE2.toE2_add, FE2.fe2_mul_eq, FE2.toE2_one]
    ring

/-- **CD-4**: `qacc6` re-executes A23 under the promise and ties the child's `accOut` to the
node's `accIn`. -/
theorem qacc6_har : AccHarStmt qacc6 := by
  intro Q lay ain yIn rxy vs own ownY hain hrxy hvs hown a gate c M hg
  obtain ⟨v0, v1, v2, v3, rfl⟩ : ∃ v0 v1 v2 v3, vs = [v0, v1, v2, v3] := by
    match vs, hvs with
    | [v0, v1, v2, v3], _ => exact ⟨v0, v1, v2, v3, rfl⟩
  refine hsA_bind (hsA_of_hs (hs_g2Zero _)) fun z hz ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Const 1 _)) fun o ho ↦ ?_
  refine hsA_bind (hsA_assertEq2s hg _ _ rfl) fun _ hA1 ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Sum _ _)) fun s hs ↦ ?_
  refine hsA_bind (hsA_of_hs (yOwn_vals hz ho _ _ v0 v1 v2 v3)) fun y hy ↦ ?_
  refine hsA_bind (hsA_assertEq2s hg _ _ rfl) fun _ hA2 ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_line6 (z := z) (t := tC a) ain (kapC a ++ rxy))) fun pts hpts ↦ ?_
  have hplen : pts.length = own.length := by
    have := congrArg List.length hpts
    simp only [List.length_map, List.length_range] at this
    rw [this, hain, hown]
  refine hsA_bind (hsA_assertEq2s hg _ _ hplen) fun _ hA3 ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_horner6 hz (hC a))) fun hv hhv ↦ ?_
  refine hsA_mono (hsA_assertEq2s hg _ _ rfl) fun _ hA4 ↦ ?_
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hA1 hA2 hA4
  -- the tie
  have hbl : ain.length = (kapC a ++ rxy).length := by
    simp [kapC, hain, hrxy, phiVarsE, selBitsE]; omega
  have hline : lineE (ain.map (ev2 M)) ((kapC a ++ rxy).map (ev2 M)) (ev2 M (tC a)) = own.map (ev2 M) := by
    rw [lineE_map z (tC a) ain _ hbl, map_ev2 own, ← hA3, hpts, List.map_map]
    refine List.map_congr_left fun i _ ↦ ?_
    simp only [Function.comp_apply, ev2, FE2.toE2_add, FE2.fe2_mul_eq]
    ring
  have hhe : hEvalE ((hC a).map (ev2 M)) (ev2 M (tC a)) = ev2 M ownY := by
    rw [← hhv]; simp only [ev2, hA4]
  have htie : accOut6 (ain.map (ev2 M), ev2 M yIn) (gdraws M a 2) (rxy.map (ev2 M))
      (scal M (a + 20) (phiVarsE + 1)) (ev2 M (ld2 (a + 20 + 2 * (phiVarsE + 1) + 1))) =
        (own.map (ev2 M), ev2 M ownY) := by
    rw [accOut6, kapC_vals, hC_vals, ← List.map_append]
    exact Prod.ext hline hhe
  refine ⟨htie, fun hP hpw evs he ↦ ?_⟩
  -- the run
  have h0 : hEvalE ((hC a).map (ev2 M)) 0 = ev2 M yIn := by
    rw [show (hC a) = ld2 (a + 20 + 2 * 0) :: (List.range phiVarsE).map (fun j ↦ ld2 (a + 20 + 2 * (j + 1)))
      from by rw [hC, List.range_succ_eq_map]; simp [List.map_map, Function.comp_def]]
    rw [List.map_cons, hEvalE_zero]
    have : (hC a).getD 0 z = ld2 (a + 20 + 2 * 0) := by simp [hC]
    rw [← this]; simp only [ev2, hA1]
  have h1 : hEvalE ((hC a).map (ev2 M)) 1 = yOwnE ([v0, v1, v2, v3].map (ev2 M)) ((kapC a).map (ev2 M)) := by
    rw [hEvalE_one, show (kapC a).map (ev2 M) = [ld2 (a + 1), ld2 (a + 11)].map (ev2 M) from rfl, ← hy,
      map_ev2, ← toE2_sum]
    simp only [ev2, ← hA2, hs, hz, zero_add]
  have hl : layItems accItems a = layItems (rep 2 [.G gKappa]) a ++
      ((List.range (phiVarsE + 1)).map (fun i ↦ LEv.e (a + 20 + 2 * i)) ++
        layItems [.G gT] (a + 20 + 2 * (phiVarsE + 1))) := by
    rw [accItems, layItems_append, layEnd_repG]; rfl
  have hR : Runs M (layItems accItems a) (accProgE Q lay (ev2 M yIn) (ain.map (ev2 M)) (rxy.map (ev2 M))
      ([v0, v1, v2, v3].map (ev2 M))) (fun _ ↦ True) := by
    unfold accProgE
    refine runs_bind' hl (runs_e2Samples M (by norm_num) 2 a) fun κ hκ ↦ ?_
    refine runs_bind' rfl (runs_e2Reads M (phiVarsE + 1) (a + 20)) fun hs' hhs ↦ ?_
    refine runs_bind' (l₁ := [_, _]) (l₂ := []) rfl (runs_e2Sample M (by norm_num) _) fun t ht ↦ ?_
    subst hκ hhs ht
    refine runs_mono (runs_require ⟨?_, ?_, ?_⟩) fun _ _ ↦ trivial
    · rw [hC_vals]; exact h0
    · rw [hC_vals, kapC_vals]; exact h1
    · have e := congrArg Prod.fst htie
      have e2 := congrArg Prod.snd htie
      simp only [accOut6] at e e2
      rw [e, e2]; exact hP
  obtain ⟨out, h1', -⟩ := hR hpw evs he
  exact h1'

end Lvm6.QD

end

-- New for lvm6 (WP CD). The child's wiring sumcheck in the node circuit (`wire6`, CD-2): `γ`, the
-- 21 plain rounds (CB's `sc2`), the matrix and region values, and `virt(r_y)` from the child's
-- `PUB` cells (one region of `2^10` words, an `eq` table over 10 coordinates) and the `1` words.

/-!
# The wiring (generator and HAR)

* **`virt_eq`**: under `Ti.Ok` and `TyLayOk Ti`, `virtE Ti pw r_y = eq(r_y^{≥10}, pb / 2^10)·
  Σ_{j<2^10} eq(r_y^{<10}, j)·pw(pb + j) + Σ_{one regions R} eq(r_y^{≥log R}, base R / 2^{log R})`
  (no `QLT` region; a `1` region's inner sum is `1`).
* **`wire6 Ti pubC v a gate`**: `γ` at `a + 1`; the start `A + γB + γ²C`; `sc2` from `a + 10`;
  matrix values at `a + 304`, region values at `a + 312`; `virt` (`pubDot6`, `onesSum6`); the gated
  check `final = (v_A + γv_B + γ²(v_D + v_W))·(Σ rv + virt)`. **`wire6_har : WireHarStmt wire6`**.
-/

set_option autoImplicit false

namespace Lvm6.QD

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm.Typed Finset
open Lvm6 (Item rep rnd)
open Lvm6.QK
open Lvm6.Ty (TInst6 wireProgE virtE wBatchE wGE regSumW regSumT gGamma gWire)
open Lvm6.Mb (kG)

/-! ## Region helpers and selector gadget -/

theorem regSumW_filter {α : Type} [AddCommMonoid α] (Ti : TInst6) (S : YSrc → Bool) (f : ℕ → α) :
    regSumW Ti S f = ((Ti.lay.yregs.filter fun r ↦ S r.src).map fun reg ↦
      ((List.range (2 ^ reg.log)).map fun i ↦ f (reg.base + i)).sum).sum := by
  unfold regSumW
  induction Ti.lay.yregs with
  | nil => rfl
  | cons r l ih =>
    by_cases h : S r.src = true
    · simp [List.filter_cons, h, ih]
    · simp [List.filter_cons, h, ih]

theorem yregsSorted_aligned : ∀ (l : List YReg), yregsSorted l = true → ∀ r ∈ l, r.base % 2 ^ r.log = 0
  | [], _, r, hr => by simp at hr
  | [x], h, r, hr => by
    simp only [yregsSorted, decide_eq_true_eq] at h
    simp only [List.mem_singleton] at hr
    exact hr ▸ h.1
  | x :: y :: l, h, r, hr => by
    simp only [yregsSorted, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hr with rfl | hr
    · exact h.1.1
    · exact yregsSorted_aligned (y :: l) h.2 r hr

theorem ok_aligned {Ti : TInst6} (hok : Ti.Ok) : ∀ r ∈ Ti.lay.yregs, r.base % 2 ^ r.log = 0 := by
  have h := hok.1
  simp only [Lay.Ok, Lay.okB, Bool.and_eq_true] at h
  exact yregsSorted_aligned _ (by tauto)

theorem find?_of_filter {α : Type} (p : α → Bool) : ∀ (l : List α) (x : α) (t : List α),
    l.filter p = x :: t → l.find? p = some x
  | [], _, _, h => by simp at h
  | y :: l, x, t, h => by
    by_cases hy : p y = true
    · simp only [List.filter_cons, hy, if_true, List.cons.injEq] at h
      obtain ⟨rfl, -⟩ := h
      simp [List.find?_cons, hy]
    · simp only [List.filter_cons, hy] at h
      simp only [List.find?_cons, hy]
      exact find?_of_filter p l x t (by simpa using h)

/-- The base of the (first) `S_flat` region. -/
def sflatBase (Ti : TInst6) : ℕ := ((Ti.lay.yregs.find? fun r ↦ r.src == .sflat).map (·.base)).getD 0

/-- `eq(pt, w)` for a constant `w`: per coordinate `r` or `1 + r`. -/
def g2Sel (z o : C2) : List C2 → ℕ → BM C2
  | [], _ => pure o
  | r :: rs, w => g2Sel z o rs (w / 2) >>= fun acc ↦
      if w % 2 = 1 then g2Mul acc r z else g2One r >>= fun r1 ↦ g2Mul acc r1 z

theorem hs_g2Sel {c : Ctx} {M : Mem} {z o : C2} (hz : z.val M = 0) (ho : o.val M = 1) :
    ∀ (rs : List C2) (w : ℕ), Hs c M (g2Sel z o rs w) (fun s ↦ ev2 M s = E2V.eqAtF (rs.map (ev2 M)) w)
  | [], w => hs_pure (by simp [ev2, ho])
  | r :: rs, w => by
    refine hs_bind (hs_g2Sel hz ho rs (w / 2)) fun acc hacc ↦ ?_
    by_cases hw : w % 2 = 1
    · simp only [hw, if_true]
      exact hs_mono (hs_g2Mul _ _ _) fun s hs ↦ by
        rw [ev2_mul hs, hacc, ev2_of_zero hz, List.map_cons, E2V.eqAtF]; simp [hw, mul_comm]
    · simp only [hw, if_false]
      exact hs_bind (hs_g2One r) fun r1 hr1 ↦ hs_mono (hs_g2Mul _ _ _) fun s hs ↦ by
        rw [ev2_mul hs, hacc, ev2_of_zero hz, List.map_cons, E2V.eqAtF]
        simp only [hw, if_false, add_zero]
        rw [mul_comm]; congr 1; simp [ev2, hr1]

theorem hs_and {c : Ctx} {M : Mem} {α : Type} {m : BM α} {P Q : α → Prop} (h1 : Hs c M m P)
    (h2 : Hs c M m Q) : Hs c M m fun o ↦ P o ∧ Q o := fun p hp ↦ ⟨h1 p hp, h2 p hp⟩

/-! ## `toE2` as a ring map -/

/-- `toE2` as a ring homomorphism. -/
def toE2Hom : FE2 →+* E2 where
  toFun := FE2.toE2
  map_one' := FE2.toE2_one
  map_mul' := FE2.fe2_mul_eq
  map_zero' := FE2.toE2_zero
  map_add' := FE2.toE2_add

theorem toE2_eqAtF : ∀ (pt : List FE2) (w : ℕ), FE2.toE2 (E2V.eqAtF pt w) = E2V.eqAtF (pt.map FE2.toE2) w
  | [], _ => by simp [E2V.eqAtF]
  | r :: rs, w => by
    rw [List.map_cons, E2V.eqAtF, E2V.eqAtF, FE2.fe2_mul_eq, toE2_eqAtF rs]
    split_ifs <;> simp

/-! ## Blocks of an aligned region -/

theorem eqAtF_block (ry : List E2) {b log i : ℕ} (hal : b % 2 ^ log = 0) (hi : i < 2 ^ log)
    (hlog : log ≤ ry.length) :
    E2V.eqAtF ry (b + i) = E2V.eqAtF (ry.take log) i * E2V.eqAtF (ry.drop log) (b / 2 ^ log) := by
  have htl : (ry.take log).length = log := by simp [hlog]
  conv_lhs => rw [← List.take_append_drop log ry]
  rw [eqAtF_append, htl, eqAtF_mod (ry.take log), htl]
  have h1 : (b + i) % 2 ^ log = i := by rw [Nat.add_mod, hal, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hi]
  have h2 : (b + i) / 2 ^ log = b / 2 ^ log := by
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hal
    rw [hk, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hi, add_zero,
      Nat.mul_div_cancel_left _ (by positivity)]
  rw [h1, h2]

theorem yregsSorted_fits : ∀ (l : List YReg), yregsSorted l = true → ∀ r ∈ l, r.base + 2 ^ r.log ≤ 2 ^ yVars
  | [], _, r, hr => by simp at hr
  | [x], h, r, hr => by
    simp only [yregsSorted, decide_eq_true_eq] at h
    simp only [List.mem_singleton] at hr
    exact hr ▸ h.2
  | x :: y :: l, h, r, hr => by
    simp only [yregsSorted, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨-, h1⟩, h2⟩ := h
    have hy := yregsSorted_fits (y :: l) h2 y (List.mem_cons_self ..)
    rcases List.mem_cons.mp hr with rfl | hr
    · exact le_trans h1 (le_trans (Nat.le_add_right _ _) hy)
    · exact yregsSorted_fits (y :: l) h2 r hr

theorem ok_log {Ti : TInst6} (hok : Ti.Ok) : ∀ r ∈ Ti.lay.yregs, r.log ≤ yVars := by
  intro r hr
  have h := hok.1
  simp only [Lay.Ok, Lay.okB, Bool.and_eq_true] at h
  have := yregsSorted_fits _ (by tauto) r hr
  have h2 : 2 ^ r.log ≤ 2 ^ yVars := by omega
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h2

/-- A region's `eq` sum against `f`, split at the region's alignment. -/
theorem region_sum (ry : List E2) (hry : ry.length = yVars) (b log : ℕ) (hal : b % 2 ^ log = 0)
    (hlog : log ≤ yVars) (f : ℕ → E2) :
    ((List.range (2 ^ log)).map fun i ↦ E2V.eqAtF ry (b + i) * f (b + i)).sum =
      E2V.eqAtF (ry.drop log) (b / 2 ^ log) *
        ∑ j ∈ range (2 ^ log), E2V.eqAtF (ry.take log) j * f (b + j) := by
  rw [lsum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [eqAtF_block ry hal (Finset.mem_range.mp hj) (by omega)]; ring

/-- The `1` regions. -/
def onesOf (Ti : TInst6) : List YReg := Ti.lay.yregs.filter fun r ↦ r.src == .one

/-- **`virt` under CD's layout.** -/
theorem virt_eq {Ti : TInst6} (hok : Ti.Ok) (hlay : TyLayOk Ti) (pw : ℕ → FK) (ry : List E2)
    (hry : ry.length = yVars) :
    virtE Ti pw ry = E2V.eqAtF (ry.drop 10) (pubBase Ti / 2 ^ 10) *
        ∑ j ∈ range (2 ^ 10), E2V.eqAtF (ry.take 10) j * kG (pw (pubBase Ti + j)) +
      ((onesOf Ti).map fun R ↦ E2V.eqAtF (ry.drop R.log) (R.base / 2 ^ R.log)).sum := by
  obtain ⟨-, hpub, hnq⟩ := hlay
  have hqlt : Ti.lay.yregs.filter (fun r ↦ r.src == .qlt) = [] := by
    rw [List.filter_eq_nil_iff]; intro r hr; simpa using hnq r hr
  have hmem : (⟨pubBase Ti, 10, .pub⟩ : YReg) ∈ Ti.lay.yregs := by
    have : (⟨pubBase Ti, 10, .pub⟩ : YReg) ∈ Ti.lay.yregs.filter (fun r ↦ r.src == .pub) := by
      rw [hpub]; exact List.mem_singleton_self _
    exact (List.mem_filter.mp this).1
  unfold virtE regSumT
  rw [regSumW_filter, regSumW_filter, regSumW_filter, hpub, hqlt]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hp := region_sum ry hry (pubBase Ti) 10 (ok_aligned hok _ hmem) (ok_log hok _ hmem)
    (fun y ↦ kG (pw y))
  refine congrArg₂ (· + ·) hp ?_
  rw [onesOf]
  refine congrArg List.sum (List.map_congr_left fun R hR ↦ ?_)
  have hR' := (List.mem_filter.mp hR).1
  have hs := region_sum ry hry R.base R.log (ok_aligned hok _ hR') (ok_log hok _ hR') (fun _ ↦ 1)
  simp only [mul_one] at hs ⊢
  have hl : (ry.take R.log).length = R.log := by simp [hry, ok_log hok _ hR']
  have h1 : ∑ j ∈ range (2 ^ R.log), E2V.eqAtF (ry.take R.log) j = 1 := by
    have := sum_eqAtF (ry.take R.log); rwa [hl] at this
  rw [hs, h1, mul_one]

/-! ## Gadgets -/

/-- `Σ_{j<2^10} eq(lo, j)·pub_j` (the `eq` table, then the dot with the `PUB` cells as `K` values). -/
def pubDot6 (z o : C2) (lo : List C2) (pc : ℕ → Cell) : BM C2 :=
  g2EqTab z [o] lo >>= fun tab ↦
    g2Dot z ((List.range (2 ^ 10)).map fun j ↦ (tab.getD j z, kC2 (pc j) z.re))

/-- `Σ_R eq(r_y^{≥log R}, base R / 2^{log R})` over the `1` regions. -/
def onesSum6 (z o : C2) (ry : List C2) : List YReg → BM C2
  | [] => pure z
  | R :: Rs => g2Sel z o (ry.drop R.log) (R.base / 2 ^ R.log) >>= fun s ↦
      onesSum6 z o ry Rs >>= fun t ↦ g2Add s t

theorem hs_onesSum6 {c : Ctx} {M : Mem} {z o : C2} (hz : z.val M = 0) (ho : o.val M = 1) (ry : List C2) :
    ∀ Rs : List YReg, Hs c M (onesSum6 z o ry Rs) (fun s ↦ ev2 M s =
      (Rs.map fun R ↦ E2V.eqAtF ((ry.map (ev2 M)).drop R.log) (R.base / 2 ^ R.log)).sum)
  | [] => hs_pure (by simp [ev2_of_zero hz])
  | R :: Rs => hs_bind (hs_g2Sel hz ho _ _) fun s hs ↦ hs_bind (hs_onesSum6 hz ho ry Rs) fun t ht ↦
      hs_mono (hs_g2Add _ _) fun r hr ↦ by
        rw [ev2_add hr, hs, ht, List.map_cons, List.sum_cons, List.map_drop]

theorem getD_map_val (M : Mem) (l : List C2) (z : C2) (j : ℕ) :
    (l.getD j z).val M = (l.map (C2.val M)).getD j (z.val M) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[j]? <;> rfl

theorem hs_pubDot6 {c : Ctx} {M : Mem} {z o : C2} (hz : z.val M = 0) (ho : o.val M = 1) (lo : List C2)
    (hlo : lo.length = 10) (pc : ℕ → Cell) :
    Hs c M (pubDot6 z o lo pc) (fun s ↦ ev2 M s =
      ∑ j ∈ range (2 ^ 10), E2V.eqAtF (lo.map (ev2 M)) j * kG ((pc j).val M).c₀) :=
  hs_bind (hs_g2EqTab hz [o] lo) fun tab htab ↦ hs_mono (hs_g2Dot z _) fun s hs ↦ by
    have hz' : (z.re.val M).c₀ = 0 := congrArg FE2.re hz
    have htab' : tab.map (C2.val M) = eqKernelF (lo.map (C2.val M)) := by
      rw [htab]; simp only [List.map_cons, List.map_nil, ho]; rfl
    rw [ev2, hs, hz, zero_add, List.map_map, lsum_range]
    change toE2Hom _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' : j < 2 ^ (lo.map (C2.val M)).length := by simpa [hlo] using Finset.mem_range.mp hj
    simp only [Function.comp_apply, map_mul]
    rw [getD_map_val, htab', hz, eqKernelF_getD, if_pos hj']
    simp only [toE2Hom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, toE2_eqAtF, List.map_map]
    congr 1
    simp only [kG, kC2, C2.val, hz']; rfl

/-- **The wiring gadget.** -/
def wire6 (Ti : TInst6) (pubC : ℕ → Cell) (v : List C2) (a : ℕ) (gate : Cell) : BM WireOutC :=
  g2Zero (ld2 a) >>= fun z ↦ g2Const 1 (ld2 a) >>= fun o ↦
  g2Mul (ld2 (a + 1)) (ld2 (a + 1)) z >>= fun γ2 ↦
  g2Mul (ld2 (a + 1)) (v.getD 1 z) (v.getD 0 z) >>= fun t1 ↦ g2Mul γ2 (v.getD 2 z) t1 >>= fun st ↦
  sc2 yVars (a + 10) st >>= fun rf ↦
  let vs := (List.range 4).map fun i ↦ ld2 (a + 304 + 2 * i)
  let rv := (List.range 4).map fun i ↦ ld2 (a + 312 + 2 * i)
  g2Add (vs.getD 2 z) (vs.getD 3 z) >>= fun sDW ↦ g2Mul (ld2 (a + 1)) (vs.getD 1 z) (vs.getD 0 z) >>= fun t2 ↦
  g2Mul γ2 sDW t2 >>= fun wg ↦ g2Sum z rv >>= fun srv ↦
  g2Sel z o (rf.1.drop 10) (pubBase Ti / 2 ^ 10) >>= fun sel ↦
  pubDot6 z o (rf.1.take 10) (fun j ↦ pubC (pubBase Ti + j)) >>= fun pd ↦ g2Mul sel pd z >>= fun pv ↦
  onesSum6 z o rf.1 (onesOf Ti) >>= fun ones ↦ g2Add pv ones >>= fun virt ↦ g2Add srv virt >>= fun zt ↦
  g2Mul wg zt z >>= fun m ↦ g2Add rf.2 m >>= fun d ↦ g2Assert d gate >>= fun _ ↦ pure ⟨rf.1, vs, rv⟩

/-- **CD-2**: `wire6` re-executes the wiring. -/
theorem wire6_har : WireHarStmt wire6 := by
  intro Ti hok hlay pubC v hv a gate c M hg
  obtain ⟨A, B, C, rfl⟩ : ∃ A B C, v = [A, B, C] := by
    match v, hv with
    | [A, B, C], _ => exact ⟨A, B, C, rfl⟩
  refine hsA_bind (hsA_of_hs (hs_g2Zero _)) fun z hz ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Const 1 _)) fun o ho ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun γ2 hγ2 ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun t1 ht1 ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun st hst ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_and (sc2_runs (c := c) gWire (by norm_num) yVars (a + 10) st)
    (hs_sc2 yVars (a + 10) st))) fun rf hrf2 ↦ ?_
  obtain ⟨hrf, hlen, -⟩ := hrf2
  have hrl : rf.1.length = yVars := by rw [hlen]; simp [sc2Ans]
  refine hsA_bind (hsA_of_hs (hs_g2Add _ _)) fun sDW hsDW ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun t2 ht2 ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun wg hwg ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Sum _ _)) fun srv hsrv ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Sel hz ho _ _)) fun sel hsel ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_pubDot6 hz ho _ (by simp [hrl, yVars]) _)) fun pd hpd ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun pv hpv ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_onesSum6 hz ho _ _)) fun ones hones ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Add _ _)) fun virt hvirt ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Add _ _)) fun zt hzt ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun m hm ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Add _ _)) fun d hd ↦ ?_
  refine hsA_bind (hsA_g2Assert d gate hg) fun _ h0 ↦ hsA_pure ?_
  show Runs M (layItems wireItems a) _ _
  set γ := ev2 M (ld2 (a + 1))
  have hst' : ev2 M st = wBatchE γ ([A, B, C].map (ev2 M)) := by
    rw [ev2_mul hst, ev2_mul ht1, ev2_mul hγ2, ev2_of_zero hz]
    simp only [wBatchE, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ]
    ring
  have hvirt' : ev2 M virt = virtE Ti (fun y ↦ ((pubC y).val M).c₀) (rf.1.map (ev2 M)) := by
    rw [virt_eq hok hlay _ _ (by simp [hrl]), ev2_add hvirt, ev2_mul hpv, ev2_of_zero hz, add_zero, hsel,
      hpd, hones, ← List.map_drop, ← List.map_take]
  have hfin : ev2 M rf.2 = wGE γ (((List.range 4).map fun i ↦ ld2 (a + 304 + 2 * i)).map (ev2 M)) *
      (sumF (((List.range 4).map fun i ↦ ld2 (a + 312 + 2 * i)).map (ev2 M)) +
        virtE Ti (fun y ↦ ((pubC y).val M).c₀) (rf.1.map (ev2 M))) := by
    rw [ev2_eq_of_add (hd.symm.trans h0), ev2_mul hm, ev2_of_zero hz, add_zero, ev2_add hzt, hvirt',
      ev2_mul hwg, ev2_mul ht2, ev2_add hsDW, ev2_mul hγ2, ev2_of_zero hz]
    congr 1
    · rw [show List.range 4 = [0, 1, 2, 3] from rfl]
      simp only [wGE, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ]
      ring
    · congr 1
      simp only [ev2, hsrv, hz, zero_add, sumF, toE2_sum, List.map_map]
      rw [List.sum_eq_foldl]; rfl
  have hl : layItems wireItems a = layItems [.G gGamma] a ++
      (layItems (rep yVars (rnd 2 gWire)) (a + 10) ++
        ((List.range 4).map (fun i ↦ LEv.e (a + 304 + 2 * i)) ++
          ((List.range 4).map (fun i ↦ LEv.e (a + 312 + 2 * i)) ++ []))) := by
    rw [wireItems, layItems_append, layItems_append, layEnd_append, layEnd_repR2]; rfl
  unfold wireProgE
  refine runs_bind' hl (l₁ := [_, _]) (runs_e2Sample M (by norm_num) a) fun g hg' ↦ ?_
  subst hg'
  rw [← hst']
  refine runs_bind' rfl hrf fun res hres ↦ ?_
  refine runs_bind' rfl (runs_e2Reads M 4 (a + 304)) fun vs hvs ↦ ?_
  refine runs_bind' (l₂ := []) rfl (runs_e2Reads M 4 (a + 312)) fun rv hrv ↦ ?_
  refine runs_bind' (l₁ := []) (l₂ := []) rfl (runs_require ?_) fun _ _ ↦ runs_pure ⟨hres.1, ?_, ?_⟩
  · rw [hres.1, hres.2, hvs, hrv, hfin]; rfl
  · rw [hvs, scal, List.map_map]; rfl
  · rw [hrv, scal, List.map_map]; rfl

end Lvm6.QD
