/-
  Submodule 2B (Part 2 — Level-2 `H-PQ2` Verifier Program, Stream Layout, No-OOD L1→L2 Glue,
  and Complete `BM` LoopIR HAR `pq2FinHar` replacing `Lvm6QCFin` on `every` `M = 22`).

  Parameters (`Lvm6PQ2Params17`):
  * `m = 9`, `COEFS = 512`, `R = 8`, `ht = 17`, `w2 = 17`, `SAMPLES = 80`, `sc = 13` (`4 + 4 + 5`),
    `g_smp = 1`, `g_sc = 2`, `g_zeta = 6`, `g_gamma = 4`, `g_query = 17`, `kq = 2`, `cc = 7`.
  * L1→L2 glue drops ONLY L1 OOD (no `E(1)` query_sum):
    `s2 = σ_fold + Σ_{j<46} λ^(j+1) · leaf_j`, `w2(y) = w1(r1, y) + Σ_{j<46} λ^(j+1) · col(pos_j, y)`.
  * 100% forward-deterministic LoopIR (`r3typed`-solvable with ZERO witness hints):
    - `allImNonZeroG` checks `ξ_t, ζ ∉ K` (`81` imaginary parts in `151` K-rows),
    - single cross-query `montBatchInvG` inverts `eq_mid[15]` and all `17 * 81 = 1,377` query
      denominators `(x_q + ξ_t)` and `(Ŵ_4(x_q) + ζ)` in ONE batch,
    - `unpackB32G` unpacks `256` `K`-words `w_i = g_{2i} + x·g_{2i+1}` into `512` `B32` cells
      with `g_511 = 0`,
    - `tauCheckG` checks `τ(G_E(x_q)) = g(x_q)` for all `17` queries with ZERO bit decomposition.
-/
import Lvm6QCPQ2Alg
import Lvm6PQ2Params17
import Lvm6QCFin
import Lvm6QCFinV

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Lvm6.QC.PQ2

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK Lvm6.QC
open Lvm6 (Item Level rnd)
open Lvm6.K (kReads)
open Finset

variable {c : Ctx} {M : Mem}

/-! ## 1. `W13At` Weight Interface & L1→L2 No-OOD Glue (`lam^(j+1)`) -/

/-- A `13`-variable multiaffine weight gadget for Level-2 `H-PQ2` (`sc = 13`, `ℓ₂ = 0`). -/
def W13At (Pre : Mem → Prop) (Φ : List E2 → E2) (G : List C2 → Cell → BM C2) : Prop :=
  ∀ (c : Ctx) (M : Mem), Pre M → ∀ (τ : List C2), τ.length = 13 → ∀ (gate : Cell), gate.val M = 1 →
    HsA c M (G τ gate) fun o => ev2 M o = Φ (τ.map (ev2 M))

/-- Bridge any `WAt (ℓ := 0)` weight gadget with `w.1 = 13` into `W13At`. -/
theorem wAtToW13 {Pre : Mem → Prop} {w : Whir.WtE.Wt (0 + 0)} {wG : List RndC → List C2 → Cell → BM C2}
    (hw1 : w.1 = 13) (hW : WAt Pre w wG) : W13At Pre w.2 (wG []) := by
  intro c M hP τ hτ gate hgate
  exact hW c M hP [] [] List.Forall₂.nil rfl τ (hτ.trans hw1.symm) gate hgate

/-- Claim glue without OOD: `σ + Σ_{k<t} λ^(k+1) · c_k`. -/
noncomputable def gluedCNoOod {t : ℕ} (σ lam : E2) (c : Fin t → E2) : E2 :=
  σ + ∑ k : Fin t, lam ^ ((k : ℕ) + 1) * c k

/-- Power-sum accumulator starting at `λ^(m+1)`. -/
noncomputable def psV1 (lam : E2) : List E2 → ℕ → E2
  | [], _ => 0
  | v :: vs, m => lam ^ (m + 1) * v + psV1 lam vs (m + 1)

theorem psV1_ofFn (lam : E2) : ∀ (t : ℕ) (f : Fin t → E2) (m : ℕ),
    psV1 lam (List.ofFn f) m = ∑ k : Fin t, lam ^ (m + (k : ℕ) + 1) * f k
  | 0, _, _ => by simp [psV1]
  | t + 1, f, m => by
    rw [List.ofFn_succ, psV1, psV1_ofFn lam t, Fin.sum_univ_succ]
    have e : ∀ k : Fin t, m + 1 + (k : ℕ) + 1 = m + ((k.succ : Fin (t + 1)) : ℕ) + 1 :=
      fun k => by simp only [Fin.val_succ]; omega
    simp only [e, Fin.val_zero, Nat.add_zero]

theorem hs_psumG1 {z : C2} (hz : z.val M = 0) (lam : C2) : ∀ (vs : List C2) (m : ℕ) (pw acc : C2),
    ev2 M pw = ev2 M lam ^ m →
    Hs c M (psumG z lam vs pw acc) fun r => ev2 M r = ev2 M acc + psV1 (ev2 M lam) (vs.map (ev2 M)) m
  | [], _, _, _, _ => hs_pure (by simp [psV1])
  | v :: vs, m, pw, acc, hpw => by
    have hp1 : ev2 M pw * ev2 M lam = ev2 M lam ^ (m + 1) := by rw [hpw]; ring
    refine hs_bind (hs_g2Mul pw lam z) fun pw' hpw' => hs_bind (hs_g2Mul pw' v acc) fun acc' hacc' =>
      hs_mono (hs_psumG1 hz lam vs (m + 1) pw' acc' (by
        rw [ev2_mul hpw', ev2_of_zero hz, add_zero, hp1])) fun r hr => ?_
    rw [hr, ev2_mul hacc', ev2_mul hpw', ev2_of_zero hz, add_zero, hp1]
    simp only [List.map_cons, psV1]
    ring

/-- **L1→L2 No-OOD claim glue gadget**: `s2 = σ_fold + Σ_{j<t} λ^(j+1) · c_j`. -/
def claimGlueNoOodG (σc : C2) (rc : List RndC) (lam : C2) (cs : List C2) : BM C2 :=
  foldsCG σc rc >>= fun σf =>
  g2Zero σc >>= fun z =>
  g2Const 1 z >>= fun one =>
  psumG z lam cs one σf

/-- **HAR of `claimGlueNoOodG`**: computes `σ_fold + Σ_{j<t} λ^(j+1) · c_j` (no OOD term). -/
theorem claimGlueNoOodHar (σc : C2) (rc : List RndC) (rs : List (Whir.Rnd E2))
    (lamC : C2) (lam : E2) (csC : List C2) {t : ℕ} (cs : Fin t → E2)
    (hr : RndsRep M rc rs) (hlam : ev2 M lamC = lam) (hcs : csC.map (ev2 M) = List.ofFn cs) :
    HsA c M (claimGlueNoOodG σc rc lamC csC) fun s =>
      ev2 M s = gluedCNoOod (Whir.foldsC rs.length rs (ev2 M σc)) lam cs := by
  unfold claimGlueNoOodG
  refine hsA_of_hs (hs_bind (hs_foldsCG rc σc) fun σf hσf =>
    hs_bind (hs_g2Zero σc) fun z hz =>
    hs_bind (hs_g2Const 1 z) fun one hone => ?_)
  have hone1 : ev2 M one = ev2 M lamC ^ 0 := by
    show FE2.ringEquivE2 (one.val M) = 1
    rw [hone, map_one]
  refine hs_mono (hs_psumG1 hz lamC csC 0 one σf hone1) fun s hs => ?_
  rw [hs, hσf rs hr, hcs, psV1_ofFn, hlam, gluedCNoOod]
  simp only [Nat.zero_add]

/-- Column-weight sum starting at `λ^(m+1)`. -/
noncomputable def colsV1 (lam : E2) (col : ℕ → E2) : List ℕ → ℕ → E2
  | [], _ => 0
  | x :: xs, m => lam ^ (m + 1) * col x + colsV1 lam col xs (m + 1)

theorem colsV1_ofFn (lam : E2) (col : ℕ → E2) : ∀ (t : ℕ) (f : Fin t → ℕ) (m : ℕ),
    colsV1 lam col (List.ofFn f) m = ∑ k : Fin t, lam ^ (m + (k : ℕ) + 1) * col (f k)
  | 0, _, _ => by simp [colsV1]
  | t + 1, f, m => by
    rw [List.ofFn_succ, colsV1, colsV1_ofFn lam col t, Fin.sum_univ_succ]
    have e : ∀ k : Fin t, m + 1 + (k : ℕ) + 1 = m + ((k.succ : Fin (t + 1)) : ℕ) + 1 :=
      fun k => by simp only [Fin.val_succ]; omega
    simp only [e, Fin.val_zero, Nat.add_zero]

theorem hsA_colsGW1 {z one : C2} (hz : z.val M = 0) (hone : ev2 M one = 1) (lam : C2)
    (y : List C2) {ν nw : ℕ} (hν : ν ≤ nw) : ∀ (xs : List Cell) (wss : List (List C2)) (m : ℕ)
      (pw acc : C2), WsRep M xs wss nw → ev2 M pw = ev2 M lam ^ m →
      HsA c M (colsGW z one lam y ν wss pw acc) fun r => ev2 M r = ev2 M acc +
        colsV1 (ev2 M lam) (fun x => Whir.colL ν x (y.map (ev2 M))) (xs.map fun x => kToNat (kv M x)) m
  | [], [], _, _, _, _, _ => hsA_pure (by simp [colsV1])
  | [], _ :: _, _, _, _, h, _ => absurd h (by simp [WsRep])
  | _ :: _, [], _, _, _, h, _ => absurd h (by simp [WsRep])
  | x :: xs, ws :: wss, m, pw, acc, hw, hpw => by
    simp only [WsRep, List.map_cons, List.cons.injEq] at hw
    have hp1 : ev2 M pw * ev2 M lam = ev2 M lam ^ (m + 1) := by rw [hpw]; ring
    refine hsA_bind (hsA_of_hs (hs_g2Mul pw lam z)) fun pw' hpw' =>
      hsA_bind (hsA_prodFG hz hone ν (colFac z one ws)
        (fun i X => 1 + (X * (ws.map (ev2 M)).getD i 0 + X))
        (fun i x' => hsA_of_hs (hs_colFac hz hone ws i x')) y) fun cv hcv =>
      hsA_bind (hsA_of_hs (hs_g2Mul pw' cv acc)) fun acc' hacc' =>
      hsA_mono (hsA_colsGW1 hz hone lam y hν xs wss (m + 1) pw' acc' hw.2 (by
        rw [ev2_mul hpw', ev2_of_zero hz, add_zero, hp1])) fun r hr => ?_
    rw [hr, ev2_mul hacc', ev2_mul hpw', ev2_of_zero hz, add_zero, hp1, hcv,
      ← colL_eqW ν nw _ hν _ (by rw [hw.1, ofBits_kToNat])]
    simp only [List.map_cons, colsV1]
    ring

/-- **L1→L2 No-OOD glued weight**: `w2(y) = w1(r1, y) + Σ_{j<t} λ^(j+1) · col(pos_j, y)`. -/
noncomputable def wGlueNoOodE (ν t h : ℕ) (w : Whir.WtE.Wt 0) (lam : E2) (ps : Fin t → Fin (2 ^ h)) :
    List E2 → E2 :=
  fun y => w.2 y + ∑ k : Fin t, lam ^ ((k : ℕ) + 1) * Whir.colL ν (ps k) y

/-- **L1→L2 No-OOD weight glue gadget** (`glueGWNoOod`): produces a `W13At` gadget for `w2(y)`. -/
def glueGWNoOod (wGp : List RndC → List C2 → Cell → BM C2) (rcP : List RndC)
    (lam : C2) (ν : ℕ) (wss : List (List C2)) (τ : List C2) (gate : Cell) : BM C2 :=
  wGp rcP τ gate >>= fun pv =>
  g2Zero lam >>= fun z =>
  g2Const 1 z >>= fun one =>
  colsGW z one lam τ ν wss one pv

/-- **HAR of `glueGWNoOod`**: `W13At` for `w2(y) = w1(r1, y) + Σ_{j<t} λ^(j+1) · col(pos_j, y)`. -/
theorem glueHarWNoOod {t h ℓ nw : ℕ} (h13 : 13 ≤ nw)
    (w : Whir.WtE.Wt (0 + ℓ)) (Pre : Mem → Prop) (wGp : List RndC → List C2 → Cell → BM C2)
    (hw1 : w.1 = 13) (hwp : WAt Pre w wGp)
    (rcP : List RndC) (rs : List (Whir.Rnd E2)) (lamC : C2) (lam : E2)
    (psC : List Cell) (ps : Fin t → Fin (2 ^ h)) (wss : List (List C2)) (hlenP : rs.length = ℓ) :
    W13At (fun M => Pre M ∧ RndsRep M rcP rs ∧ ev2 M lamC = lam ∧
        psC.map (fun x => kToNat (kv M x)) = List.ofFn (fun k => (ps k : ℕ)) ∧ WsRep M psC wss nw)
      (wGlueNoOodE 13 t h (Whir.wFolds Whir.WtE ℓ rs w) lam ps)
      (glueGWNoOod wGp rcP lamC 13 wss) := by
  intro c M ⟨hP, hrP, hlam, hps, hws⟩ τ hτ gate hgate
  unfold glueGWNoOod
  refine hsA_bind (hwp c M hP rcP rs hrP hlenP τ (hτ.trans hw1.symm) gate hgate) fun pv hpv =>
    hsA_bind (hsA_of_hs (hs_g2Zero lamC)) fun z hz =>
    hsA_bind (hsA_of_hs (hs_g2Const 1 z)) fun one hone => ?_
  have hone' : ev2 M one = 1 := by
    show FE2.ringEquivE2 (one.val M) = 1
    rw [hone, map_one]
  refine hsA_mono (hsA_colsGW1 hz hone' lamC τ h13 psC wss 0 one pv hws (by rw [pow_zero]; exact hone'))
    fun r hr => ?_
  rw [hr, hpv, hps, colsV1_ofFn, hlam, wGlueNoOodE]
  simp only [Nat.zero_add]

/-! ## 2. Level-1 `H-PQ2` Sampling Phase (`pq2SmpP`, `layPQ2Smp`, `pq2SmpHar`) -/

/-- `H-PQ2` L1 sampling output: `80` points `ξ_t`, `80` batching scalars `α_t`, `80` answers `v_t`. -/
structure PQ2Smp where
  xi : List E2
  alpha : List E2
  v : List E2

/-- Stream cells for `PQ2Smp` (zero circuit rows). -/
structure PQ2SmpC where
  xi : List C2
  alpha : List C2
  v : List C2

/-- Representation of `PQ2Smp` by `PQ2SmpC` in memory `M`. -/
def PQ2SmpRep (M : Mem) (sc : PQ2SmpC) (s : PQ2Smp) : Prop :=
  sc.xi.map (ev2 M) = s.xi ∧ sc.alpha.map (ev2 M) = s.alpha ∧ sc.v.map (ev2 M) = s.v

theorem isK_ansAt (a j : ℕ) : isKC2 (ansAt a j) := by
  unfold ansAt; split <;> exact ⟨rfl, rfl⟩

/-- Stream cells of the `H-PQ2` sampling block `[.G gSmp, .D 159, .E 80, .B]` starting at `aSmp`. -/
def pq2SmpCells (aSmp : ℕ) : PQ2SmpC where
  xi := (List.range 80).map fun t => ansAt aSmp (2 * t)
  alpha := (List.range 80).map fun t => ansAt aSmp (2 * t + 1)
  v := (List.range 80).map fun t => ld2 (aSmp + 1441 + 2 * t)

theorem pq2SmpCells_isK (aSmp : ℕ) :
    (∀ x ∈ (pq2SmpCells aSmp).xi, isKC2 x) ∧
    (∀ x ∈ (pq2SmpCells aSmp).alpha, isKC2 x) ∧
    (∀ x ∈ (pq2SmpCells aSmp).v, isKC2 x) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro x hx <;> rcases List.mem_map.mp hx with ⟨t, _, rfl⟩
  · exact isK_ansAt aSmp (2 * t)
  · exact isK_ansAt aSmp (2 * t + 1)
  · exact isK_ld2 _

/-- Opening slots of the L1 `H-PQ2` sampling block (`1,610` lanes total). -/
def layPQ2Smp (gSmp aSmp : ℕ) : List OEv :=
  bl (layItems [.G gSmp, .D 159, .E 80, .B] aSmp)

/-- Verifier program of the L1 `H-PQ2` sampling block (`80` pairs `(ξ_t, α_t)`, `80` answers `v_t`, bind). -/
noncomputable def pq2SmpP (gSmp : ℕ) : VerifierProgram PQ2Smp :=
  Whir.chalE2.grp gSmp 159 >>= fun ds =>
  Whir.readFs Whir.chalE2 80 >>= fun vs =>
  Whir.chalE2.sep >>= fun _ =>
  pure ⟨(List.range 80).map (fun t => ds.getD (2 * t) 0),
        (List.range 80).map (fun t => ds.getD (2 * t + 1) 0),
        vs⟩

theorem layPQ2Smp_eq (gSmp aSmp : ℕ) :
    layPQ2Smp gSmp aSmp =
      bl (layItems [.G gSmp, .D 159] aSmp) ++
        (bl (layItems [.E 80] (aSmp + 1441)) ++ [.b (.d (aSmp + 1601) 0)]) := by
  unfold layPQ2Smp
  have h1 : layItems [.G gSmp, .D 159, .E 80, .B] aSmp =
      layItems [.G gSmp, .D 159] aSmp ++ layItems [.E 80, .B] (aSmp + 1441) := by
    have := layItems_append [.G gSmp, .D 159] [.E 80, .B] aSmp
    simpa [layEnd] using this
  have h2 : layItems [.E 80, .B] (aSmp + 1441) =
      layItems [.E 80] (aSmp + 1441) ++ layItems [.B] (aSmp + 1601) := by
    have := layItems_append [.E 80] [.B] (aSmp + 1441)
    simpa [layEnd] using this
  rw [h1, h2]
  simp only [bl, layItems, List.map_append, List.map_cons, List.map_nil, List.append_nil]

/-- **HAR of `pq2SmpP`**: `pq2SmpCells aSmp` represents the L1 `H-PQ2` sample block (0 rows). -/
theorem pq2SmpHar (gSmp : ℕ) (hg : gSmp ≤ 64) (aSmp : ℕ) (gate : Cell) :
    HarO gate (pure (pq2SmpCells aSmp)) (pq2SmpP gSmp) (layPQ2Smp gSmp aSmp) PQ2SmpRep := by
  intro c M _
  refine hsA_pure ?_
  unfold pq2SmpP
  refine runsO_bind' (layPQ2Smp_eq gSmp aSmp) (runsO_ground M hg 159 aSmp) fun ds hds =>
    runsO_bind' rfl (runsO_readFs M 80 (aSmp + 1441)) fun vs hvs =>
    runsO_bind' (List.append_nil _).symm (runsO_sep M (aSmp + 1601)) fun _ _ =>
    runsO_pure ?_
  refine ⟨?_, ?_, ?_⟩
  · simp only [pq2SmpCells, List.map_map]
    refine List.map_congr_left fun t ht => ?_
    have ht80 : t < 80 := List.mem_range.mp ht
    exact (ground_ans hds (by omega : 2 * t ≤ 159)).symm
  · simp only [pq2SmpCells, List.map_map]
    refine List.map_congr_left fun t ht => ?_
    have ht80 : t < 80 := List.mem_range.mp ht
    exact (ground_ans hds (by omega : 2 * t + 1 ≤ 159)).symm
  · rw [hvs]; simp only [pq2SmpCells, scal, List.map_map]; exact List.map_congr_left fun _ _ => rfl

/-! ## 3. Sumcheck Loop, `K`-Word Reads, Cross-Query Batch Denominators, and Query Loop -/

/-- `R`-round degree-2 sumcheck loop returning `(challenges, final_claim)`. -/
noncomputable def scLoopP (g : ℕ) : ℕ → List E2 → E2 → VerifierProgram (List E2 × E2)
  | 0, τ, cl => pure (τ, cl)
  | R + 1, τ, cl =>
    Whir.readF Whir.chalE2 >>= fun c0 =>
    Whir.readF Whir.chalE2 >>= fun c2 =>
    Whir.chalE2.grp g 0 >>= fun v =>
    scLoopP g R (τ ++ [v.getD 0 0]) (Whir.roundPoly cl c0 c2 (v.getD 0 0))

theorem sc2_runsLoop {g : ℕ} (hg : g ≤ 64) : ∀ (R q : ℕ) (claim : C2),
    Hs c M (sc2 R q claim) fun o => o.1.length = R ∧ ∀ (τ : List E2) (cl : E2),
      RunsO M (bl (layItems (Lvm6.rep R (rnd 2 g)) q)) (scLoopP g R τ cl)
        fun res => cl = ev2 M claim → res = (τ ++ o.1.map (ev2 M), ev2 M o.2)
  | 0, q, claim => hs_pure ⟨rfl, fun τ cl =>
      runsO_of_eq rfl (runsO_pure fun hcl => by rw [hcl]; simp)⟩
  | R + 1, q, claim => by
    refine hs_bind (hs_scRound2 q claim) fun rc ⟨h1, h2⟩ =>
      hs_bind (sc2_runsLoop hg R (q + 14) rc.2) fun res ⟨hlen, hres⟩ =>
      hs_pure ⟨by simp [hlen], fun τ cl => ?_⟩
    have hl : bl (layItems (Lvm6.rep (R + 1) (rnd 2 g)) q) = bl (layItems [.E 1] q) ++
        (bl (layItems [.E 1] (q + 2)) ++ (bl (layItems [.G g, .D 0] (q + 4)) ++
          bl (layItems (Lvm6.rep R (rnd 2 g)) (q + 14)))) := by
      rw [rep_succ, lay_rnd2]
      simp [layItems, bl]
    show RunsO M _ (Whir.readF Whir.chalE2 >>= fun c0 => Whir.readF Whir.chalE2 >>= fun c2 =>
      Whir.chalE2.grp g 0 >>= fun v => scLoopP g R (τ ++ [v.getD 0 0])
        (Whir.roundPoly cl c0 c2 (v.getD 0 0))) _
    refine runsO_bind' hl (runsO_readF M q) fun c0 hc0 =>
      runsO_bind' rfl (runsO_readF M (q + 2)) fun c2 hc2 =>
      runsO_bind' rfl (runsO_ground M hg 0 (q + 4)) fun v hv => ?_
    have hr : v.getD 0 0 = ev2 M (ld2 (q + 5)) := by rw [hv]; rfl
    rw [hr]
    refine runsO_mono (hres (τ ++ [ev2 M (ld2 (q + 5))]) _) fun res' hres' hcl => ?_
    rw [hres' (by rw [hcl, hc0, hc2]; exact roundPoly_ev2 h2), h1]
    simp only [List.map_cons, List.append_assoc, List.singleton_append]

theorem runsO_kReads (M : Mem) (n a : ℕ) :
    RunsO M (bl (layItems [.K n] a)) (kReads n) (· = words M a n) := by
  simp only [layItems, List.append_nil]
  exact runsO_lift (runs_kReads M n a)

private theorem isK_mapB_C2 {α : Type} (f : α → BM C2) (hf : ∀ a, Hs c M (f a) fun r => isKC2 r) :
    ∀ l : List α, Hs c M (mapB f l) fun rs => ∀ r ∈ rs, isKC2 r
  | [] => hs_pure fun _ h => absurd h List.not_mem_nil
  | a :: l =>
    hs_bind (hf a) fun r hr =>
    hs_bind (isK_mapB_C2 f hf l) fun rs hrs =>
    hs_pure fun u hu => by rcases List.mem_cons.mp hu with rfl | hu'; exacts [hr, hrs u hu']

theorem isK_g2EqTab {z : C2} : ∀ (tab pt : List C2), (∀ e ∈ tab, isKC2 e) →
    Hs c M (g2EqTab z tab pt) fun t => ∀ e ∈ t, isKC2 e
  | _, [], htab => hs_pure htab
  | tab, r :: rs, _ =>
    hs_bind (hs_bind (isK_g2One r) fun r1 _ =>
      hs_bind (isK_mapB_C2 (fun e => g2Mul e r1 z) (fun e => isK_g2Mul e r1 z) tab) fun lo hlo =>
      hs_bind (isK_mapB_C2 (fun e => g2Mul e r z) (fun e => isK_g2Mul e r z) tab) fun hi hhi =>
      hs_pure fun u hu => by rcases List.mem_append.mp hu with h1 | h2; exacts [hlo u h1, hhi u h2])
      fun t ht => isK_g2EqTab t rs ht

/-- Add a `K`-cell `x` into the real part of an `E2`-cell `e`: `algebraMap x + e` (`1` K-row!). -/
def kAddE2G (x : Cell) (e : C2) : BM C2 :=
  kAdd x e.re >>= fun r0 => pure ⟨r0, e.im⟩

theorem hs_kAddE2G (x : Cell) {e : C2} (he : isKC2 e) :
    Hs c M (kAddE2G x e) fun r => isKC2 r ∧ ev2 M r = algebraMap K E2 (kv M x) + ev2 M e :=
  hs_bind (hs_kAdd x e.re) fun r0 ⟨hr0ty, hr0⟩ => hs_pure ⟨⟨hr0ty, he.2⟩, by
    have he0 : (ev2 M e).re = kv M e.re := rfl
    have he1 : (ev2 M e).im = kv M e.im := rfl
    refine QuadraticAlgebra.ext ?_ ?_
    · rw [ev2_mk, QuadraticAlgebra.re_add, algebraMap_E2, he0]; exact hr0
    · rw [ev2_mk, QuadraticAlgebra.im_add, algebraMap_E2, he1]; simp⟩

/-- Pure `E2` reference list of `|s_xi| + 1` denominators for one query `(x, w4)`. -/
noncomputable def queryDenomsE (s_xi : List E2) (zeta : E2) (x w4 : K) : List E2 :=
  s_xi.map (fun xi => algebraMap K E2 x + xi) ++ [algebraMap K E2 w4 + zeta]

/-- Build the `|s_xi| + 1` denominators `(x + ξ_t)` and `(w4 + ζ)` for one query (`81` K-rows!). -/
def queryDenomsOneG (s_xi : List C2) (zeta : C2) (xq w4q : Cell) : BM (List C2) :=
  mapB (kAddE2G xq) s_xi >>= fun dXi =>
  kAddE2G w4q zeta >>= fun dN =>
  pure (dXi ++ [dN])

private theorem hs_mapB_isK_ev2 {α : Type} (f : α → BM C2) (g : α → E2) : ∀ l : List α,
    (∀ a ∈ l, Hs c M (f a) fun r => isKC2 r ∧ ev2 M r = g a) →
    Hs c M (mapB f l) fun rs => (∀ r ∈ rs, isKC2 r) ∧ rs.map (ev2 M) = l.map g
  | [], _ => hs_pure ⟨fun _ h => absurd h List.not_mem_nil, rfl⟩
  | a :: l, hf =>
    hs_bind (hf a (by simp)) fun r ⟨hrk, hr⟩ =>
    hs_bind (hs_mapB_isK_ev2 f g l fun b hb => hf b (List.mem_cons_of_mem _ hb)) fun rs ⟨hrsk, hrs⟩ =>
    hs_pure ⟨fun u hu => by rcases List.mem_cons.mp hu with rfl | hu'; exacts [hrk, hrsk u hu'],
      by simp [hr, hrs]⟩

theorem hs_queryDenomsOneG {s_xi : List C2} {zeta : C2}
    (hxiK : ∀ x ∈ s_xi, isKC2 x) (hzetaK : isKC2 zeta) (xq w4q : Cell) :
    Hs c M (queryDenomsOneG s_xi zeta xq w4q) fun ds =>
      (∀ d ∈ ds, isKC2 d) ∧
      ds.map (ev2 M) = queryDenomsE (s_xi.map (ev2 M)) (ev2 M zeta) (kv M xq) (kv M w4q) :=
  hs_bind (hs_mapB_isK_ev2 (kAddE2G xq) (fun xi => algebraMap K E2 (kv M xq) + ev2 M xi) s_xi
    fun xi hxi => hs_kAddE2G xq (hxiK xi hxi)) fun dXi ⟨hdXik, hdXi⟩ =>
  hs_bind (hs_kAddE2G w4q hzetaK) fun dN ⟨hdNk, hdN⟩ =>
  hs_pure ⟨
    fun u hu => by
      rcases List.mem_append.mp hu with h1 | h2
      · exact hdXik u h1
      · rw [List.mem_singleton.mp h2]; exact hdNk,
    by simp [queryDenomsE, hdXi, hdN, List.map_map]⟩

/-- Build denominators for all queries in parallel lists `(ps, whs)`. -/
def queryDenomsAllG (zK : Cell) (s_xi : List C2) (zeta : C2) :
    List Cell → List (List Cell) → BM (List (List C2))
  | x :: ps, wh :: whs =>
    queryDenomsOneG s_xi zeta x (wh.getD 4 zK) >>= fun d1 =>
    queryDenomsAllG zK s_xi zeta ps whs >>= fun rest =>
    pure (d1 :: rest)
  | _, _ => pure []

theorem hs_queryDenomsAllG {zK : Cell} (hzK : kv M zK = 0) {s_xi : List C2} {zeta : C2}
    (hxiK : ∀ x ∈ s_xi, isKC2 x) (hzetaK : isKC2 zeta) :
    ∀ (ps : List Cell) (whs : List (List Cell)),
      Hs c M (queryDenomsAllG zK s_xi zeta ps whs) fun dss =>
        (∀ ds ∈ dss, ∀ d ∈ ds, isKC2 d) ∧
        dss.map (·.map (ev2 M)) =
          List.zipWith (fun x wh => queryDenomsE (s_xi.map (ev2 M)) (ev2 M zeta) x (wh.getD 4 0))
            (ps.map (kv M)) (whs.map (·.map (kv M)))
  | [], _ => hs_pure ⟨fun _ h => absurd h List.not_mem_nil, rfl⟩
  | _ :: _, [] => hs_pure ⟨fun _ h => absurd h List.not_mem_nil, rfl⟩
  | x :: ps, wh :: whs =>
    hs_bind (hs_queryDenomsOneG hxiK hzetaK x (wh.getD 4 zK)) fun d1 ⟨hd1k, hd1⟩ =>
    hs_bind (hs_queryDenomsAllG hzK hxiK hzetaK ps whs) fun rest ⟨hrestk, hrest⟩ =>
    hs_pure ⟨
      fun ds hds => by rcases List.mem_cons.mp hds with rfl | hds'; exacts [hd1k, hrestk ds hds'],
      by
        have hw4 : kv M (wh.getD 4 zK) = (wh.map (kv M)).getD 4 0 := by
          rw [← hzK, List.getD_map]
        simp only [List.map_cons, List.zipWith_cons_cons, hd1, hw4, hrest]⟩

/-- Map `whatKG` over all query positions. -/
def whatKAllG (zK : Cell) (n : ℕ) : List Cell → BM (List (List Cell))
  | [] => pure []
  | x :: ps => whatKG zK x n >>= fun wh => whatKAllG zK n ps >>= fun rest => pure (wh :: rest)

theorem hs_whatKAllG {zK : Cell} (hzK : kv M zK = 0) (n : ℕ) (hn : n ≤ 9) :
    ∀ ps : List Cell, (∀ x ∈ ps, x.ty = .K) →
      Hs c M (whatKAllG zK n ps) fun whs =>
        (∀ wh ∈ whs, ∀ u ∈ wh, u.ty = .K) ∧
        whs.map (·.map (kv M)) = ps.map (fun x => whatK (domRootsFK.map FK.toBF64) (kv M x) n)
  | [], _ => hs_pure ⟨fun _ h => absurd h List.not_mem_nil, rfl⟩
  | x :: ps, hps =>
    hs_bind (hs_whatKG hzK (hps x (by simp)) n hn) fun wh ⟨hwhty, hwh⟩ =>
    hs_bind (hs_whatKAllG hzK n hn ps fun u hu => hps u (List.mem_cons_of_mem _ hu))
      fun rest ⟨hrestty, hrest⟩ =>
    hs_pure ⟨
      fun w hw => by rcases List.mem_cons.mp hw with rfl | hw'; exacts [hwhty, hrestty w hw'],
      by simp [hwh, hrest]⟩

/-- Split flat batch-inversion outputs into per-query `(invXi, invN)` pairs (`m = 80` samples). -/
def splitInvs (z : C2) (m : ℕ) : ℕ → List C2 → List (List C2 × C2)
  | 0, _ => []
  | n + 1, l => (l.take m, l.getD m z) :: splitInvs z m n (l.drop (m + 1))

private theorem splitInvs_spec {z : C2} (hz0 : ev2 M z = 0) (m : ℕ) :
    ∀ (n : ℕ) (invFlat : List C2) (dss : List (List E2)),
      dss.length = n →
      (∀ ds ∈ dss, ds.length = m + 1) →
      invFlat.map (ev2 M) = dss.flatten.map (·⁻¹) →
      (splitInvs z m n invFlat).length = n ∧
      ∀ k (_hk : k < n),
        let p := (splitInvs z m n invFlat).getD k ([], z)
        let ds := dss.getD k []
        (∀ t < m, (p.1.map (ev2 M)).getD t 0 = (ds.getD t 0)⁻¹) ∧
        ev2 M p.2 = (ds.getD m 0)⁻¹
  | 0, _, [], _, _, _ => ⟨rfl, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | 0, _, _ :: _, hlen, _, _ => absurd hlen (by simp)
  | _ + 1, _, [], hlen, _, _ => absurd hlen (by simp)
  | n + 1, invFlat, ds :: dss, hlen, hdslen, hmap => by
    have hds : ds.length = m + 1 := hdslen ds (by simp)
    have hdss_len : dss.length = n := by simpa using hlen
    have hdss_each : ∀ d ∈ dss, d.length = m + 1 := fun d hd => hdslen d (List.mem_cons_of_mem _ hd)
    have hflat : invFlat.map (ev2 M) = ds.map (·⁻¹) ++ dss.flatten.map (·⁻¹) := by
      simpa [List.flatten_cons, List.map_append] using hmap
    have htake : (invFlat.take m).map (ev2 M) = (ds.take m).map (·⁻¹) := by
      rw [List.map_take, hflat, List.take_append_of_le_length (by simp [hds]), ← List.map_take]
    have hgetm : ev2 M (invFlat.getD m z) = (ds.getD m 0)⁻¹ := by
      have hm_lt : m < (invFlat.map (ev2 M)).length := by rw [hflat]; simp [hds]; omega
      have hm_in : m < invFlat.length := by simpa using hm_lt
      have heq := List.getElem_of_eq hflat hm_lt
      simp only [List.getElem_map] at heq
      rw [List.getElem_append_left (by simp [hds]), List.getElem_map] at heq
      rw [List.getD_eq_getElem _ _ hm_in, heq, List.getD_eq_getElem _ _ (by omega)]
    have hdrop : (invFlat.drop (m + 1)).map (ev2 M) = dss.flatten.map (·⁻¹) := by
      rw [List.map_drop, hflat, List.drop_append_of_le_length (by simp [hds])]
      simp [hds]
    obtain ⟨hrec_len, hrec⟩ := splitInvs_spec hz0 m n (invFlat.drop (m + 1)) dss hdss_len hdss_each hdrop
    refine ⟨by simp [splitInvs, hrec_len], fun k hk => ?_⟩
    cases k with
    | zero =>
      simp only [splitInvs, List.getD_cons_zero]
      refine ⟨fun t ht => ?_, hgetm⟩
      rw [htake]
      have ht_ds : t < ds.length := by omega
      have ht_tk : t < (ds.take m).length := by simp [hds]; omega
      rw [List.getD_eq_getElem _ _ (by simpa using ht_tk), List.getElem_map,
        List.getElem_take, List.getD_eq_getElem _ _ ht_ds]
    | succ k' =>
      simp only [splitInvs, List.getD_cons_succ]
      exact hrec k' (by omega)

/-- Per-query `H-PQ2` check loop (`tau(G_E(x_q)) = g(x_q)`). -/
def pq2QueryLoopG (z : C2) (oneK : Cell) (s_v s_alpha gammaT gamma0 wCoeffs eq4 : List C2)
    (gCells : List Cell) (gate : Cell) :
    List (List Cell) → List (List (Option ℕ)) → List (List C2 × C2) → BM Unit
  | wh :: whs, row :: rows, (invXi, invN) :: invs =>
    novelKG z.re oneK wh >>= fun nov =>
    let nov4 := nov.take 16
    dotE2KG z gamma0 nov4 >>= fun g0x =>
    dotE2KG z wCoeffs nov4 >>= fun wx =>
    dotKCellG z.re gCells nov >>= fun gp =>
    let lanes := lanesC false z.re 4 row
    gEAtG z lanes s_v s_alpha gammaT eq4 invXi g0x wx invN >>= fun ge =>
    tauCheckG z.re ge gp gate >>= fun _ =>
    pq2QueryLoopG z oneK s_v s_alpha gammaT gamma0 wCoeffs eq4 gCells gate whs rows invs
  | _, _, _ => pure ()

theorem hsA_pq2QueryLoopG {z : C2} (hz : z.val M = 0) (hzK : isKC2 z)
    {oneK : Cell} (honeTy : oneK.ty = .K) (honeK : kv M oneK = 1)
    (s_v s_alpha gammaT gamma0 wCoeffs eq4 : List C2)
    (gCells : List Cell) (hgK : ∀ g ∈ gCells, g.ty = .K)
    (s_xi : List E2) (zeta : E2) {gate : Cell} (hgate : gate.val M = 1) :
    ∀ (xs : List K) (whs : List (List Cell)) (rows : List (List (Option ℕ))) (invs : List (List C2 × C2)),
      whs.length = xs.length → rows.length = xs.length → invs.length = xs.length →
      (∀ k (_hk : k < xs.length),
        let xq := xs.getD k 0
        let whq := (whs.getD k []).map (kv M)
        let w4q := whq.getD 4 0
        let pr := invs.getD k ([], z)
        (∀ t < 80, (pr.1.map (ev2 M)).getD t 0 = (algebraMap K E2 xq + s_xi.getD t 0)⁻¹) ∧
        ev2 M pr.2 = (algebraMap K E2 w4q + zeta)⁻¹) →
      HsA c M (pq2QueryLoopG z oneK s_v s_alpha gammaT gamma0 wCoeffs eq4 gCells gate whs rows invs)
        fun _ => ∀ k (_hk : k < xs.length),
          let xq := xs.getD k 0
          let whq := (whs.getD k []).map (kv M)
          let w4q := whq.getD 4 0
          let nov := novelK whq
          let nov4 := nov.take 16
          let g0x := (List.zipWith (fun e k => e * algebraMap K E2 k) (gamma0.map (ev2 M)) nov4).sum
          let wx := (List.zipWith (fun e k => e * algebraMap K E2 k) (wCoeffs.map (ev2 M)) nov4).sum
          let gp := (List.zipWith (· * ·) (gCells.map (kv M)) nov).sum
          let lanes := (List.range 16).map fun s => Whir.laneVal false ((rowsOf M rows).getD k []) s
          tauE2 (gEAtE lanes xq w4q (s_v.map (ev2 M)) (s_alpha.map (ev2 M)) s_xi
            (gammaT.map (ev2 M)) (eq4.map (ev2 M)) g0x wx zeta) = gp
  | [], whs, rows, invs, h1, h2, h3, _ => by
    cases whs <;> cases rows <;> cases invs <;>
      first | exact hsA_pure (fun _ hk => absurd hk (Nat.not_lt_zero _)) | simp at h1 h2 h3
  | _ :: _, [], _, _, h1, _, _, _ => absurd h1 (by simp)
  | _ :: _, _ :: _, [], _, _, h2, _, _ => absurd h2 (by simp)
  | _ :: _, _ :: _, _ :: _, [], _, _, h3, _ => absurd h3 (by simp)
  | x :: xs, wh :: whs, row :: rows, (invXi, invN) :: invs, h1, h2, h3, hinv => by
    have hz0 := ev2_of_zero hz
    have hzre : kv M z.re = 0 := kv_re_zero hz0
    have hinv0 := hinv 0 (by simp)
    simp only [List.getD_cons_zero] at hinv0
    unfold pq2QueryLoopG
    refine hsA_bind (hsA_of_hs (hs_novelKG hzre honeTy honeK wh)) fun nov ⟨hnovK, hnov⟩ =>
      hsA_bind (hsA_of_hs (hs_dotE2KG z gamma0 (nov.take 16) hzK
        (fun u hu => hnovK u (List.mem_of_mem_take hu)))) fun g0x ⟨_, hg0x⟩ =>
      hsA_bind (hsA_of_hs (hs_dotE2KG z wCoeffs (nov.take 16) hzK
        (fun u hu => hnovK u (List.mem_of_mem_take hu)))) fun wx ⟨_, hwx⟩ =>
      hsA_bind (hsA_of_hs (hs_dotKCellG z.re gCells nov hgK)) fun gp hgp =>
      hsA_bind (hsA_of_hs (hs_gEAtG hz (lanesC false z.re 4 row) s_v s_alpha gammaT eq4 invXi
        g0x wx invN x ((wh.map (kv M)).getD 4 0) s_xi zeta hinv0.1 hinv0.2)) fun ge ⟨hgeK, hge⟩ =>
      hsA_bind (hsA_tauCheckG hzre hgeK.1 gp hgate) fun _ htau =>
      hsA_mono (hsA_pq2QueryLoopG hz hzK honeTy honeK s_v s_alpha gammaT gamma0 wCoeffs eq4
        gCells hgK s_xi zeta hgate xs whs rows invs (by simpa using h1) (by simpa using h2)
        (by simpa using h3) (fun k hk => by
          have h := hinv (k + 1) (by simp; omega)
          simpa only [List.getD_cons_succ] using h)) fun _ hrest k hk => ?_
    cases k with
    | zero =>
      simp only [List.getD_cons_zero, rowsOf, List.map_cons]
      have hlanes : (lanesC false z.re 4 row).map (ev2 M) =
          (List.range 16).map fun s => Whir.laneVal false (row.map (lw M)) s := by
        simp only [lanesC, List.map_map]
        refine List.map_congr_left fun s _ => ?_
        exact ev2_laneC hzre false row s
      rw [← hlanes]
      have hg0x' : ev2 M g0x =
          (List.zipWith (fun e k => e * algebraMap K E2 k) (gamma0.map (ev2 M))
            ((novelK (wh.map (kv M))).take 16)).sum := by
        rw [hg0x, hz0, zero_add, List.map_take, hnov]
      have hwx' : ev2 M wx =
          (List.zipWith (fun e k => e * algebraMap K E2 k) (wCoeffs.map (ev2 M))
            ((novelK (wh.map (kv M))).take 16)).sum := by
        rw [hwx, hz0, zero_add, List.map_take, hnov]
      have hgp' : kv M gp = (List.zipWith (· * ·) (gCells.map (kv M)) (novelK (wh.map (kv M)))).sum := by
        rw [hgp, hzre, zero_add, hnov]
      rw [← hg0x', ← hwx', ← hgp', ← hge]
      exact htau
    | succ k' =>
      have hk' : k' < xs.length := by simpa using hk
      simpa only [List.getD_cons_succ, rowsOf, List.map_cons] using hrest k' hk'

/-! ## 4. Level-2 `H-PQ2` Layout, Verifier Program (`pq2FinP`), Generator (`pq2FinGen`), and HAR (`pq2FinHar`) -/

/-- Level-2 `H-PQ2` openings cursor (`13*14 + 74 + 895 + 293 = 1,444` lanes after `a`). -/
def pq2OpenAt (a : ℕ) : ℕ := a + 1444

/-- Opening slots of Level-2 `H-PQ2` from lane `a` (matching `Lvm6PQ2Params17.s66PQ2`). -/
def layPQ2Fin (lev : Level) (wdI gT gZ gG gQ a : ℕ) : List OEv :=
  bl (layItems (Lvm6.rep 13 (rnd 2 gT)) a) ++
  bl (layItems [.E 32, .G gZ] (a + 182)) ++
  bl (layItems [.E 15, .G gG, .D 95] (a + 256)) ++
  bl (layItems [.K 256, .B, .G gQ, .D 2] (a + 1151)) ++
  [.o (openRows lev wdI (pq2OpenAt a - 4) 17)]

/-- Output cells of `pq2FinGen`. -/
structure PQ2FinOutC where
  rs : List C2
  h : List C2
  zeta : C2
  v15 : List C2
  gammaT : List C2
  gamma0 : List C2
  gWords : List Cell
  ps : List Cell

/-- Algebraic acceptance predicate of Level-2 `H-PQ2` (`m=9, COEFS=512, SAMPLES=80, w2=17, sc=13`). -/
def pq2FinOK (Φ : List E2 → E2) (smp : PQ2Smp) (rs : List E2) (cl : E2) (h : List E2) (zeta : E2)
    (v15 gammaT gamma0 : List E2) (gWords : List K) (pos : Fin 17 → ℕ) (rows : List (List K)) : Prop :=
  let eq4 := eqKernelF (rs.take 4)
  let eqMid := eqKernelF ((rs.drop 4).take 4)
  let eqHi := eqKernelF (rs.drop 8)
  let eqMid15 := eqMid.getD 15 0
  let hEqHi := (List.zipWith (· * ·) h eqHi).sum
  let hx := (List.zipWith (· * ·) h (xPrimeE zeta)).sum
  let vMid := (List.zipWith (· * ·) v15 (eqMid.take 15)).sum
  let v15Val := (hx + vMid) * eqMid15⁻¹
  let vAll := v15 ++ [v15Val]
  let wCoeffs := wModNE gamma0 vAll zeta
  let gCoeffs := unpackB32K gWords
  ((∀ t < 80, (smp.xi.getD t 0).im ≠ 0) ∧ zeta.im ≠ 0) ∧
  (Φ rs * hEqHi = cl ∧ eqMid15 ≠ 0) ∧
  (gCoeffs.getD 511 0 = 0) ∧
  (∀ q : Fin 17,
    let xq := pointB32 17 (pos q)
    let wh := whatK (domRootsFK.map FK.toBF64) xq 9
    let w4 := wh.getD 4 0
    let nov := novelK wh
    let nov4 := nov.take 16
    let g0x := (List.zipWith (fun e k => e * algebraMap K E2 k) gamma0 nov4).sum
    let wx := (List.zipWith (fun e k => e * algebraMap K E2 k) wCoeffs nov4).sum
    let gp := (List.zipWith (· * ·) gCoeffs nov).sum
    let lanes := (List.range 16).map fun s => Whir.laneVal false (rows.getD q.val []) s
    (∀ t < 80, algebraMap K E2 xq + smp.xi.getD t 0 ≠ 0) ∧
    algebraMap K E2 w4 + zeta ≠ 0 ∧
    tauE2 (gEAtE lanes xq w4 smp.v smp.alpha smp.xi gammaT eq4 g0x wx zeta) = gp)

/-- **Level-2 `H-PQ2` verifier oracle program** (`m=9, COEFS=512, SAMPLES=80, w2=17, sc=13`). -/
noncomputable def pq2FinP (gT gZ gG gQ i : ℕ) (Φ : List E2 → E2) (smp : PQ2Smp) (σ : E2) :
    VerifierProgram Bool :=
  scLoopP gT 13 [] σ >>= fun ⟨rs, cl⟩ =>
  Whir.readFs Whir.chalE2 32 >>= fun h =>
  Whir.chalE2.grp gZ 0 >>= fun zv =>
  Whir.readFs Whir.chalE2 15 >>= fun v15 =>
  Whir.chalE2.grp gG 95 >>= fun gv =>
  kReads 256 >>= fun gWords =>
  Whir.chalE2.sep >>= fun _ =>
  Whir.chalE2.grp gQ 2 >>= fun qv =>
  let pos := pq2Pos (kq := 2) (t := 17) 17 7 (fun j => qv.getD j 0)
  VerifierProgram.queryOpenings i (List.ofFn pos) >>= fun rows =>
  pure (@decide (pq2FinOK Φ smp rs cl h (zv.getD 0 0) v15
    ((List.range 80).map fun t => gv.getD t 0)
    ((List.range 16).map fun j => gv.getD (80 + j) 0)
    gWords pos rows) (Classical.propDecidable _))

/-- **Level-2 `H-PQ2` pure-forward `BM` LoopIR generator** (replacing `Lvm6.QC.finGen`). -/
def pq2FinGen (posG : (Fin 3 → C2) → Cell → BM (List Cell))
    (wG : List C2 → Cell → BM C2)
    (lev : Level) (wdI a : ℕ) (smpC : PQ2SmpC) (σc : C2) (gate : Cell) : BM PQ2FinOutC :=
  let hCells := (List.range 32).map fun j => ld2 (a + 182 + 2 * j)
  let zetaC := ld2 (a + 247)
  let v15Cells := (List.range 15).map fun j => ld2 (a + 256 + 2 * j)
  let gammaTCells := (List.range 80).map fun t => ansAt (a + 286) t
  let gamma0Cells := (List.range 16).map fun j => ansAt (a + 286) (80 + j)
  let gWordCells := (List.range 256).map fun j => kc (a + 1151 + j)
  let rows := openRows lev wdI (pq2OpenAt a - 4) 17
  g2Zero σc >>= fun z =>
  g2Const 1 z >>= fun one =>
  kLin 0 1 z.re z.re >>= fun oneK =>
  sc2 13 a σc >>= fun sr =>
  g2EqTab z [one] (sr.1.take 4) >>= fun eq4 =>
  g2EqTab z [one] ((sr.1.drop 4).take 4) >>= fun eqMid =>
  g2EqTab z [one] (sr.1.drop 8) >>= fun eqHi =>
  wG sr.1 gate >>= fun wv =>
  g2Dot z (hCells.zip eqHi) >>= fun hEqHi =>
  g2Mul wv hEqHi sr.2 >>= fun clDiff =>
  g2Assert clDiff gate >>= fun _ =>
  allImNonZeroG z.re (smpC.xi ++ [zetaC]) gate >>= fun _ =>
  posG (fun j => ansAt (a + 1416) j) gate >>= fun ps =>
  whatKAllG z.re 9 ps >>= fun whs =>
  queryDenomsAllG z.re smpC.xi zetaC ps whs >>= fun qDenoms =>
  montBatchInvG z one (eqMid.getD 15 z :: qDenoms.flatten) gate >>= fun invs =>
  let invEqMid15 := invs.headD z
  let invPairs := splitInvs z 80 17 invs.tail
  xPrimeG z one zetaC >>= fun xp =>
  g2Dot z (hCells.zip xp) >>= fun hx =>
  g2Dot z (v15Cells.zip (eqMid.take 15)) >>= fun vMid =>
  g2Add hx vMid >>= fun vNum =>
  g2Mul vNum invEqMid15 z >>= fun v15Val =>
  wModNG z gamma0Cells (v15Cells ++ [v15Val]) zetaC >>= fun wCoeffs =>
  unpackB32G z.re gWordCells >>= fun gCells =>
  assert0 (gCells.getD 511 z.re) gate >>= fun _ =>
  pq2QueryLoopG z oneK smpC.v smpC.alpha gammaTCells gamma0Cells wCoeffs eq4 gCells gate
    whs rows invPairs >>= fun _ =>
  pure ⟨sr.1, hCells, zetaC, v15Cells, gammaTCells, gamma0Cells, gWordCells, ps⟩

theorem layPQ2Fin_eq (lev : Level) (wdI gT gZ gG gQ a : ℕ) :
    layPQ2Fin lev wdI gT gZ gG gQ a =
      bl (layItems (Lvm6.rep 13 (rnd 2 gT)) a) ++
        (bl (layItems [.E 32] (a + 182)) ++
          (bl (layItems [.G gZ, .D 0] (a + 246)) ++
            (bl (layItems [.E 15] (a + 256)) ++
              (bl (layItems [.G gG, .D 95] (a + 286)) ++
                (bl (layItems [.K 256] (a + 1151)) ++
                  ([.b (.d (a + 1407) 0)] ++
                    (bl (layItems [.G gQ, .D 2] (a + 1416)) ++
                      [.o (openRows lev wdI (pq2OpenAt a - 4) 17)]))))))) := by
  unfold layPQ2Fin
  have h1 : layItems [.E 32, .G gZ] (a + 182) =
      layItems [.E 32] (a + 182) ++ layItems [.G gZ, .D 0] (a + 246) := by
    simp [layItems]
  have h2 : layItems [.E 15, .G gG, .D 95] (a + 256) =
      layItems [.E 15] (a + 256) ++ layItems [.G gG, .D 95] (a + 286) := by
    have := layItems_append [.E 15] [.G gG, .D 95] (a + 256)
    simpa [layEnd] using this
  have h3 : layItems [.K 256, .B, .G gQ, .D 2] (a + 1151) =
      layItems [.K 256] (a + 1151) ++ (layItems [.B] (a + 1407) ++ layItems [.G gQ, .D 2] (a + 1416)) := by
    have ha : layItems [.K 256, .B, .G gQ, .D 2] (a + 1151) =
        layItems [.K 256] (a + 1151) ++ layItems [.B, .G gQ, .D 2] (a + 1407) := by
      have := layItems_append [.K 256] [.B, .G gQ, .D 2] (a + 1151)
      simpa [layEnd] using this
    have hb : layItems [.B, .G gQ, .D 2] (a + 1407) =
        layItems [.B] (a + 1407) ++ layItems [.G gQ, .D 2] (a + 1416) := by
      have := layItems_append [.B] [.G gQ, .D 2] (a + 1407)
      simpa [layEnd] using this
    rw [ha, hb]
  rw [h1, h2, h3]
  simp only [bl, layItems, List.map_append, List.map_cons,
    List.append_assoc, List.cons_append, List.nil_append, List.append_nil]

private theorem map_zip_mul_ev2' : ∀ (xs ys : List C2),
    ((xs.zip ys).map fun e => ev2 M e.1 * ev2 M e.2) =
      List.zipWith (· * ·) (xs.map (ev2 M)) (ys.map (ev2 M))
  | [], _ => rfl
  | _ :: _, [] => rfl
  | _ :: xs, _ :: ys => congrArg (List.cons _) (map_zip_mul_ev2' xs ys)

private theorem getD_mem_or_default {α : Type} (l : List α) (j : ℕ) (d : α) :
    l.getD j d ∈ l ∨ l.getD j d = d := by
  by_cases hj : j < l.length
  · left; rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
  · right; rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hj)]

private theorem flatten_map_eq {α β : Type} (f : α → β) : ∀ (xss : List (List α)),
    xss.flatten.map f = (xss.map (·.map f)).flatten
  | [] => rfl
  | xs :: xss => by simp [List.flatten_cons, List.map_append, flatten_map_eq f xss]

/-- **HAR of `pq2FinGen` (`pq2FinHar`)**: re-executes `pq2FinP` on `layPQ2Fin` and returns `true`
whenever `Pre M`, `PQ2SmpRep M smpC smp`, `smpC.xi.length = 80`, and `ev2 M σc = σ`. -/
theorem pq2FinHar
    (posG : (Fin 3 → C2) → Cell → BM (List Cell))
    (hpos : PosB32OK 17 (pq2Pos (kq := 2) (t := 17) 17 7) posG)
    (Φ : List E2 → E2) (Pre : Mem → Prop) (wG : List C2 → Cell → BM C2)
    (hw : W13At Pre Φ wG)
    (gT gZ gG gQ i : ℕ) (hgT : gT ≤ 64) (hgZ : gZ ≤ 64) (hgG : gG ≤ 64) (hgQ : gQ ≤ 64)
    (lev : Level) (wdI a : ℕ)
    (smp : PQ2Smp) (smpC : PQ2SmpC) (hxiLen : smpC.xi.length = 80)
    (hxiK : ∀ x ∈ smpC.xi, isKC2 x)
    (σ : E2) (σc : C2) (gate : Cell) :
    HarO gate (pq2FinGen posG wG lev wdI a smpC σc gate)
      (pq2FinP gT gZ gG gQ i Φ smp σ)
      (layPQ2Fin lev wdI gT gZ gG gQ a)
      fun M _ out => Pre M → PQ2SmpRep M smpC smp → ev2 M σc = σ → out = true := by
  intro c M hgate
  unfold pq2FinGen
  set hCells := (List.range 32).map fun j => ld2 (a + 182 + 2 * j)
  set zetaC := ld2 (a + 247)
  set v15Cells := (List.range 15).map fun j => ld2 (a + 256 + 2 * j)
  set gammaTCells := (List.range 80).map fun t => ansAt (a + 286) t
  set gamma0Cells := (List.range 16).map fun j => ansAt (a + 286) (80 + j)
  set gWordCells := (List.range 256).map fun j => kc (a + 1151 + j)
  set rows := openRows lev wdI (pq2OpenAt a - 4) 17
  refine hsA_bind (hsA_of_hs (hs_and (isK_g2Zero σc) (hs_g2Zero σc))) fun z ⟨hzK, hz⟩ => ?_
  have hz0 : ev2 M z = 0 := ev2_of_zero hz
  have hzre : kv M z.re = 0 := kv_re_zero hz0
  refine hsA_bind (hsA_of_hs (hs_and (isK_g2Lin 1 1 z z) (hs_g2Const 1 z))) fun one ⟨honeK, hone⟩ => ?_
  have honeE : ev2 M one = 1 := by
    show FE2.ringEquivE2 (one.val M) = 1
    rw [hone, map_one]
  refine hsA_bind (hsA_of_hs (hs_kLin 0 1 z.re z.re)) fun oneK ⟨honeKty, honeKval⟩ => ?_
  have honeK1 : kv M oneK = 1 := by
    rw [honeKval, hzre, FK.toBF64_zero, FK.toBF64_one]; simp
  refine hsA_bind (hsA_of_hs (sc2_runsLoop (M := M) hgT 13 a σc)) fun sr ⟨hsrLen, hsr⟩ => ?_
  refine hsA_bind (hsA_of_hs (hs_tab hz hone (sr.1.take 4))) fun eq4 heq4 => ?_
  refine hsA_bind (hsA_of_hs (hs_and
    (isK_g2EqTab [one] ((sr.1.drop 4).take 4) fun e he => by rw [List.mem_singleton.mp he]; exact honeK)
    (hs_tab hz hone ((sr.1.drop 4).take 4)))) fun eqMid ⟨heqMidK, heqMid⟩ => ?_
  refine hsA_bind (hsA_of_hs (hs_tab hz hone (sr.1.drop 8))) fun eqHi heqHi => ?_
  refine hsA_bind (hsA_pi fun (hP : Pre M) => hw c M hP sr.1 hsrLen gate hgate) fun wv hwv => ?_
  refine hsA_bind (hsA_of_hs (hs2_dot z (hCells.zip eqHi))) fun hEqHi hhEqHi => ?_
  refine hsA_bind (hsA_of_hs (hs2_mul wv hEqHi sr.2)) fun clDiff hclDiff => ?_
  refine hsA_bind (hsA_g2Assert clDiff gate hgate) fun _ hcl0 => ?_
  have hImListK : ∀ x ∈ smpC.xi ++ [zetaC], x.im.ty = .K := fun x hx => by
    rcases List.mem_append.mp hx with h1 | h2
    · exact (hxiK x h1).2
    · rw [List.mem_singleton.mp h2]; rfl
  refine hsA_bind (hsA_allImNonZeroG hzre hgate (smpC.xi ++ [zetaC]) hImListK) fun _ hImNZ => ?_
  refine hsA_bind (hpos c M _ gate hgate) fun ps ⟨hpsK, hps⟩ => ?_
  refine hsA_bind (hsA_of_hs (hs_whatKAllG hzre 9 (by decide) ps hpsK)) fun whs ⟨_, hwhs⟩ => ?_
  refine hsA_bind (hsA_of_hs (hs_queryDenomsAllG hzre hxiK (isK_ld2 _) ps whs)) fun qDenoms ⟨hqDK, hqD⟩ => ?_
  have hallDK : ∀ d ∈ eqMid.getD 15 z :: qDenoms.flatten, isKC2 d := fun d hd => by
    rcases List.mem_cons.mp hd with rfl | hd'
    · rcases getD_mem_or_default eqMid 15 z with hm | heq
      · exact heqMidK _ hm
      · rw [heq]; exact hzK
    · obtain ⟨ds, hds, hmem⟩ := List.mem_flatten.mp hd'
      exact hqDK ds hds d hmem
  refine hsA_bind (hsA_montBatchInvG hz honeE hgate (eqMid.getD 15 z :: qDenoms.flatten) hallDK)
    fun invs ⟨hDenNZ, hInvsMap⟩ => ?_
  refine hsA_bind (hsA_of_hs (hs_xPrimeG hz honeE zetaC)) fun xp hxp => ?_
  refine hsA_bind (hsA_of_hs (hs2_dot z (hCells.zip xp))) fun hx hhx => ?_
  refine hsA_bind (hsA_of_hs (hs2_dot z (v15Cells.zip (eqMid.take 15)))) fun vMid hvMid => ?_
  refine hsA_bind (hsA_of_hs (hs2_add hx vMid)) fun vNum hvNum => ?_
  refine hsA_bind (hsA_of_hs (hs2_mul vNum (invs.headD z) z)) fun v15Val hv15Val => ?_
  refine hsA_bind (hsA_of_hs (hs_wModNG hz gamma0Cells (v15Cells ++ [v15Val]) zetaC)) fun wCoeffs hwCoeffs => ?_
  have hgWordsK : ∀ w ∈ gWordCells, w.ty = .K := fun w hw => by
    rcases List.mem_map.mp hw with ⟨_, _, rfl⟩; rfl
  refine hsA_bind (hsA_of_hs (hs_unpackB32G hzre gWordCells hgWordsK)) fun gCells ⟨hgCellsK, hgCells, _⟩ => ?_
  refine hsA_bind (hsA_assert0 hgate) fun _ hg511 => ?_
  -- Build splitInvs facts for the 17 queries
  have hpsLen : ps.length = 17 := by simpa using congrArg List.length hps
  have hwhsLen : whs.length = 17 := by
    have := congrArg List.length hwhs; simpa [hpsLen] using this
  have hrowsLen : rows.length = 17 := by simp [rows, openRows]
  have hqDenomsMap : qDenoms.map (·.map (ev2 M)) =
      List.zipWith (fun x wh => queryDenomsE (smpC.xi.map (ev2 M)) (ev2 M zetaC) x (wh.getD 4 0))
        (ps.map (kv M)) (whs.map (·.map (kv M))) := hqD
  have hqDLen : (qDenoms.map (·.map (ev2 M))).length = 17 := by
    rw [hqDenomsMap]; simp [hpsLen, hwhsLen]
  have hqDEach : ∀ ds ∈ qDenoms.map (·.map (ev2 M)), ds.length = 81 := by
    intro ds hds
    rw [hqDenomsMap] at hds
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hds
    simp [queryDenomsE, hxiLen]
  have hInvCons : invs ≠ [] := by
    intro hnil
    have := congrArg List.length hInvsMap
    simp [hnil] at this
  have hInvHead : ev2 M (invs.headD z) = (ev2 M (eqMid.getD 15 z))⁻¹ := by
    cases invs with
    | nil => exact absurd rfl hInvCons
    | cons h t => simpa using congrArg List.head? hInvsMap
  have hInvTail : invs.tail.map (ev2 M) = (qDenoms.map (·.map (ev2 M))).flatten.map (·⁻¹) := by
    cases invs with
    | nil => exact absurd rfl hInvCons
    | cons h t =>
      have htl := congrArg List.tail hInvsMap
      simp only [List.map_cons, List.tail_cons] at htl
      rw [← flatten_map_eq, List.map_map]
      exact htl
  obtain ⟨hSplitLen, hSplitSpec⟩ :=
    splitInvs_spec hz0 80 17 invs.tail (qDenoms.map (·.map (ev2 M))) hqDLen hqDEach hInvTail
  have hQInv : ∀ k (_hk : k < (ps.map (kv M)).length),
      let xq := (ps.map (kv M)).getD k 0
      let whq := (whs.getD k []).map (kv M)
      let w4q := whq.getD 4 0
      let pr := (splitInvs z 80 17 invs.tail).getD k ([], z)
      (∀ t < 80, (pr.1.map (ev2 M)).getD t 0 = (algebraMap K E2 xq + (smpC.xi.map (ev2 M)).getD t 0)⁻¹) ∧
      ev2 M pr.2 = (algebraMap K E2 w4q + ev2 M zetaC)⁻¹ := by
    intro k hk
    have hk17 : k < 17 := by simpa [hpsLen] using hk
    obtain ⟨h1, h2⟩ := hSplitSpec k hk17
    have hds_k : (qDenoms.map (·.map (ev2 M))).getD k [] =
        queryDenomsE (smpC.xi.map (ev2 M)) (ev2 M zetaC) ((ps.map (kv M)).getD k 0)
          (((whs.getD k []).map (kv M)).getD 4 0) := by
      rw [hqDenomsMap, List.getD_eq_getElem _ _ (by simp [hpsLen, hwhsLen]; exact hk17),
        List.getElem_zipWith]
      congr 1
      · rw [List.getD_eq_getElem _ _ (by simp [hpsLen]; exact hk17)]
      · congr 1
        rw [List.getElem_map, List.getD_eq_getElem whs [] (by omega)]
    rw [hds_k] at h1 h2
    refine ⟨fun t ht => ?_, ?_⟩
    · rw [h1 t ht]; unfold queryDenomsE
      rw [List.getD_eq_getElem _ _ (by simp [hxiLen]; omega),
        List.getElem_append_left (by simp [hxiLen]; omega), List.getElem_map,
        List.getD_eq_getElem (smpC.xi.map (ev2 M)) 0 (by simp [hxiLen]; exact ht)]
    · rw [h2]; unfold queryDenomsE
      rw [List.getD_eq_getElem _ _ (by simp [hxiLen]),
        List.getElem_append_right (by simp [hxiLen])]
      simp [hxiLen]
  refine hsA_bind (hsA_pq2QueryLoopG hz hzK honeKty honeK1 smpC.v smpC.alpha gammaTCells gamma0Cells
    wCoeffs eq4 gCells hgCellsK (smpC.xi.map (ev2 M)) (ev2 M zetaC) hgate (ps.map (kv M)) whs rows
    (splitInvs z 80 17 invs.tail) (by simp [hpsLen, hwhsLen]) (by simp [hpsLen, hrowsLen])
    (by simp [hpsLen, hSplitLen]) hQInv) fun _ hQueries => hsA_pure ?_
  -- Replay `pq2FinP` along `layPQ2Fin`
  unfold pq2FinP
  refine runsO_bind' (layPQ2Fin_eq lev wdI gT gZ gG gQ a) (hsr [] σ) fun ⟨rs, cl⟩ hsc =>
    runsO_bind' rfl (runsO_readFs M 32 (a + 182)) fun h hh =>
    runsO_bind' rfl (runsO_ground M hgZ 0 (a + 246)) fun zv hzv =>
    runsO_bind' rfl (runsO_readFs M 15 (a + 256)) fun v15 hv15 =>
    runsO_bind' rfl (runsO_ground M hgG 95 (a + 286)) fun gv hgv =>
    runsO_bind' rfl (runsO_kReads M 256 (a + 1151)) fun gWords hgWords =>
    runsO_bind' rfl (runsO_sep M (a + 1407)) fun _ _ =>
    runsO_bind' rfl (runsO_ground M hgQ 2 (a + 1416)) fun qv hqv =>
    runsO_bind' (List.append_nil _).symm (runsO_query M i _ rows) fun rowsVal hrowsVal =>
    runsO_pure fun hPre hSmpRep hσ => ?_
  -- Equate all stream values to their cell representations
  have hsc' : (rs, cl) = (sr.1.map (ev2 M), ev2 M sr.2) := by
    have h' := hsc hσ.symm; rw [List.nil_append] at h'; exact h'
  have hrs_eq : rs = sr.1.map (ev2 M) := congrArg Prod.fst hsc'
  have hcl_eq : cl = ev2 M sr.2 := congrArg Prod.snd hsc'
  have hh_eq : h = hCells.map (ev2 M) := by rw [hh]; simp only [hCells, scal, List.map_map]; exact List.map_congr_left fun _ _ => rfl
  have hzeta_eq : zv.getD 0 0 = ev2 M zetaC := by rw [hzv]; rfl
  have hv15_eq : v15 = v15Cells.map (ev2 M) := by rw [hv15]; simp only [v15Cells, scal, List.map_map]; exact List.map_congr_left fun _ _ => rfl
  have hgt_eq : ((List.range 80).map fun t => gv.getD t 0) = gammaTCells.map (ev2 M) := by
    simp only [gammaTCells, List.map_map]
    exact List.map_congr_left fun t ht => ground_ans hgv (by have := List.mem_range.mp ht; omega)
  have hg0_eq : ((List.range 16).map fun j => gv.getD (80 + j) 0) = gamma0Cells.map (ev2 M) := by
    simp only [gamma0Cells, List.map_map]
    exact List.map_congr_left fun j hj => ground_ans hgv (by have := List.mem_range.mp hj; omega)
  have hgw_eq : gWords = gWordCells.map (kv M) := by
    rw [hgWords]; simp only [gWordCells, words, List.map_map]
    exact List.map_congr_left fun _ _ => rfl
  have hqv_fun : (fun j : Fin 3 => qv.getD j 0) = (fun j : Fin 3 => ev2 M (ansAt (a + 1416) j)) := by
    funext j; exact ground_ans hqv (by omega)
  -- Establish the four conjunctions of `decide (pq2FinOK ...) = true`
  refine @decide_eq_true _ (Classical.propDecidable _) ?_
  unfold pq2FinOK
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. `okIm`: `ξ_t.im ≠ 0` and `ζ.im ≠ 0`
    refine ⟨fun t ht => ?_, ?_⟩
    · rw [← hSmpRep.1, List.getD_eq_getElem _ _ (by simp [hxiLen]; exact ht), List.getElem_map]
      exact hImNZ _ (List.mem_append_left _ (List.getElem_mem (by omega)))
    · rw [hzeta_eq]
      exact hImNZ zetaC (List.mem_append_right _ (List.mem_singleton_self _))
  · -- 2. `okClaim`: `Φ rs * hEqHi = cl` and `eqMid15 ≠ 0`
    have heqHi' : eqKernelF (rs.drop 8) = eqHi.map (ev2 M) := by
      rw [hrs_eq, ← List.map_drop, heqHi]
    have heqMid' : eqKernelF ((rs.drop 4).take 4) = eqMid.map (ev2 M) := by
      rw [hrs_eq, ← List.map_drop, ← List.map_take, heqMid]
    have hhEqHi' : (List.zipWith (· * ·) h (eqKernelF (rs.drop 8))).sum = ev2 M hEqHi := by
      rw [hh_eq, heqHi', ← map_zip_mul_ev2', hhEqHi, hz0, zero_add]
    have hcl_check : Φ rs * ev2 M hEqHi = ev2 M sr.2 := by
      have h0 : ev2 M clDiff = 0 := ev2_of_zero hcl0
      rw [h0, hwv hPre, ← hrs_eq] at hclDiff
      linear_combination -hclDiff - ev2 M sr.2 * two_E2
    refine ⟨by rw [hhEqHi', hcl_eq]; exact hcl_check, ?_⟩
    rw [heqMid', ← ev2_getD hz0 eqMid 15]
    exact hDenNZ _ List.mem_cons_self
  · -- 3. `okG511`: `(unpackB32K gWords).getD 511 0 = 0`
    have h511 : (gCells.map (kv M)).getD 511 0 = kv M (gCells.getD 511 z.re) := by
      rw [← hzre, List.getD_map]
    rw [hgw_eq, ← hgCells, h511, kv, hg511]; rfl
  · -- 4. `okQueries`: all 17 queries pass nonzero denominators and `tau(G_E(x_q)) = g(x_q)`
    intro q
    have hq17 : q.val < 17 := q.isLt
    have hxq : pointB32 17 (pq2Pos (kq := 2) (t := 17) 17 7 (fun j => qv.getD j 0) q) =
        (ps.map (kv M)).getD q.val 0 := by
      rw [hqv_fun, hps, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    have hwhq : whatK (domRootsFK.map FK.toBF64) ((ps.map (kv M)).getD q.val 0) 9 =
        (whs.getD q.val []).map (kv M) := by
      have h := List.getElem_of_eq hwhs (by simp [hwhsLen]; exact hq17)
      simp only [List.getElem_map] at h
      rw [List.getD_eq_getElem _ _ (by simp [hpsLen]), List.getElem_map,
        List.getD_eq_getElem whs [] (by omega), h]
    have hqD_mem : qDenoms.getD q.val [] ∈ qDenoms := by
      rw [List.getD_eq_getElem _ _ (by
        have := congrArg List.length hqD; simp [hpsLen, hwhsLen] at this; omega)]
      exact List.getElem_mem _
    have hqD_ev : (qDenoms.getD q.val []).map (ev2 M) =
        queryDenomsE (smpC.xi.map (ev2 M)) (ev2 M zetaC) ((ps.map (kv M)).getD q.val 0)
          (((whs.getD q.val []).map (kv M)).getD 4 0) := by
      have h := List.getElem_of_eq hqD (by
        have hl := congrArg List.length hqD; simp [hpsLen, hwhsLen] at hl; simp [hl]; exact hq17)
      simp only [List.getElem_map, List.getElem_zipWith] at h
      rw [List.getD_eq_getElem _ _ (by
        have hl := congrArg List.length hqD; simp [hpsLen, hwhsLen] at hl; omega), h]
      congr 1
      · rw [List.getD_eq_getElem _ _ (by simp [hpsLen]), List.getElem_map]
      · congr 1; rw [List.getD_eq_getElem whs [] (by omega)]
    have hqAllNZ : ∀ e ∈ (qDenoms.getD q.val []).map (ev2 M), e ≠ 0 := by
      intro e he
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
      exact hDenNZ d (List.mem_cons_of_mem _ (List.mem_flatten.mpr ⟨_, hqD_mem, hd⟩))
    have heq4' : eqKernelF (rs.take 4) = eq4.map (ev2 M) := by
      rw [hrs_eq, ← List.map_take, heq4]
    have heqMid' : eqKernelF ((rs.drop 4).take 4) = eqMid.map (ev2 M) := by
      rw [hrs_eq, ← List.map_drop, ← List.map_take, heqMid]
    have hv15Val_eq :
        ((List.zipWith (· * ·) h (xPrimeE (zv.getD 0 0))).sum +
          (List.zipWith (· * ·) v15 ((eqKernelF ((rs.drop 4).take 4)).take 15)).sum) *
          ((eqKernelF ((rs.drop 4).take 4)).getD 15 0)⁻¹ = ev2 M v15Val := by
      rw [hh_eq, hzeta_eq, ← hxp, ← map_zip_mul_ev2', hv15_eq, heqMid', ← List.map_take,
        ← map_zip_mul_ev2', hv15Val, hz0, add_zero, hvNum, hInvHead,
        ← ev2_getD hz0 eqMid 15, hhx, hvMid, hz0, zero_add, zero_add]
    have hwCoeffs_eq :
        wModNE ((List.range 16).map fun j => gv.getD (80 + j) 0)
          (v15 ++ [((List.zipWith (· * ·) h (xPrimeE (zv.getD 0 0))).sum +
            (List.zipWith (· * ·) v15 ((eqKernelF ((rs.drop 4).take 4)).take 15)).sum) *
            ((eqKernelF ((rs.drop 4).take 4)).getD 15 0)⁻¹]) (zv.getD 0 0) =
        wCoeffs.map (ev2 M) := by
      rw [hg0_eq, hv15Val_eq, hv15_eq, hzeta_eq, hwCoeffs, List.map_append, List.map_cons, List.map_nil]
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      rw [hxq, ← hSmpRep.1]
      apply hqAllNZ
      rw [hqD_ev]; unfold queryDenomsE
      apply List.mem_append_left
      exact List.mem_map.mpr ⟨(smpC.xi.map (ev2 M)).getD t 0,
        by rw [List.getD_eq_getElem _ _ (by simp [hxiLen]; exact ht)]; exact List.getElem_mem _, rfl⟩
    · rw [hxq, hwhq, hzeta_eq]
      apply hqAllNZ
      rw [hqD_ev]; unfold queryDenomsE
      exact List.mem_append_right _ (List.mem_singleton_self _)
    · have hq := hQueries q.val (by simp [hpsLen])
      rw [hxq, hwhq, hrowsVal, ← hSmpRep.1, ← hSmpRep.2.1, ← hSmpRep.2.2,
        hgt_eq, hwCoeffs_eq, hg0_eq, heq4', hzeta_eq, hgw_eq, ← hgCells]
      exact hq

#print axioms wAtToW13
#print axioms claimGlueNoOodHar
#print axioms glueHarWNoOod
#print axioms pq2SmpHar
#print axioms sc2_runsLoop
#print axioms pq2FinHar

end Lvm6.QC.PQ2
