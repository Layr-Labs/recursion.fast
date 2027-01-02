/-
  Stage 2D (`EV-HPQ2 + FROB6`): Level-1 H-PQ2 tail (`[.G 1, .D 159, .E 80, .B]` replacing L1 OOD)
  and OOD-free WHIR glue (`claimGlueNoOodG`, `glueGWNoOod`, `tailPQ2SmpGen`, `level1PQ2SmpGen`),
  with complete HAR theorems matching `Lvm6PQ2Params17` and `Lvm6QCPQ2`.
-/
import Lvm6QCWhir
import Lvm6QCFinV
import HPQ2Rep

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Lvm6.QC.L1PQ2

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK Lvm6.QC
open Finset

variable {c : Ctx} {M : Mem}

/-! ## 1. OOD-free query-power sums (`Σ_k λ^(m+k+1)·v_k` starting from `pw = λ^m`) -/

/-- `Σ_k λ^(m+k+1)·col(x_k)` (OOD-free query sum; at `m = 0`: `λ · Σ_k λ^k · col(x_k)`). -/
noncomputable def colsV0 (lam : E2) (col : ℕ → E2) : List ℕ → ℕ → E2
  | [], _ => 0
  | x :: xs, m => lam ^ (m + 1) * col x + colsV0 lam col xs (m + 1)

theorem colsV0_ofFn (lam : E2) (col : ℕ → E2) : ∀ (t : ℕ) (f : Fin t → ℕ) (m : ℕ),
    colsV0 lam col (List.ofFn f) m = ∑ k : Fin t, lam ^ (m + (k : ℕ) + 1) * col (f k)
  | 0, _, _ => by simp [colsV0]
  | t + 1, f, m => by
    rw [List.ofFn_succ, colsV0, colsV0_ofFn lam col t, Fin.sum_univ_succ]
    have e : ∀ k : Fin t, m + 1 + (k : ℕ) + 1 = m + ((k.succ : Fin (t + 1)) : ℕ) + 1 :=
      fun k ↦ by simp only [Fin.val_succ]; omega
    simp only [e, Fin.val_zero, Nat.add_zero]

/-- HAR of `colsGW` starting at `ev2 M pw = ev2 M lam ^ m` (at `m = 0`, `pw = one`). -/
theorem hsA_colsGW0 {z one : C2} (hz : z.val M = 0) (hone : ev2 M one = 1) (lam : C2)
    (y : List C2) {ν nw : ℕ} (hν : ν ≤ nw) : ∀ (xs : List Cell) (wss : List (List C2)) (m : ℕ)
      (pw acc : C2), WsRep M xs wss nw → ev2 M pw = ev2 M lam ^ m →
      HsA c M (colsGW z one lam y ν wss pw acc) fun r ↦ ev2 M r = ev2 M acc +
        colsV0 (ev2 M lam) (fun x ↦ Whir.colL ν x (y.map (ev2 M))) (xs.map fun x ↦ kToNat (kv M x)) m
  | [], [], _, _, _, _, _ => hsA_pure (by simp [colsV0])
  | [], _ :: _, _, _, _, h, _ => absurd h (by simp [WsRep])
  | _ :: _, [], _, _, _, h, _ => absurd h (by simp [WsRep])
  | x :: xs, ws :: wss, m, pw, acc, hw, hpw => by
    simp only [WsRep, List.map_cons, List.cons.injEq] at hw
    have hp1 : ev2 M pw * ev2 M lam = ev2 M lam ^ (m + 1) := by rw [hpw]; ring
    refine hsA_bind (hsA_of_hs (hs_g2Mul pw lam z)) fun pw' hpw' ↦
      hsA_bind (hsA_prodFG hz hone ν (colFac z one ws)
        (fun i X ↦ 1 + (X * (ws.map (ev2 M)).getD i 0 + X))
        (fun i x' ↦ hsA_of_hs (hs_colFac hz hone ws i x')) y) fun cv hcv ↦
      hsA_bind (hsA_of_hs (hs_g2Mul pw' cv acc)) fun acc' hacc' ↦
      hsA_mono (hsA_colsGW0 hz hone lam y hν xs wss (m + 1) pw' acc' hw.2 (by
        rw [ev2_mul hpw', ev2_of_zero hz, add_zero, hp1])) fun r hr ↦ ?_
    rw [hr, ev2_mul hacc', ev2_mul hpw', ev2_of_zero hz, add_zero, hp1, hcv,
      ← colL_eqW ν nw _ hν _ (by rw [hw.1, ofBits_kToNat])]
    simp only [List.map_cons, colsV0]
    ring

/-- `Σ_k λ^(m+k+1)·v_k` (OOD-free answer sum; at `m = 0`: `λ · Σ_k λ^k · v_k`). -/
noncomputable def psV0 (lam : E2) : List E2 → ℕ → E2
  | [], _ => 0
  | v :: vs, m => lam ^ (m + 1) * v + psV0 lam vs (m + 1)

theorem psV0_ofFn (lam : E2) : ∀ (t : ℕ) (f : Fin t → E2) (m : ℕ),
    psV0 lam (List.ofFn f) m = ∑ k : Fin t, lam ^ (m + (k : ℕ) + 1) * f k
  | 0, _, _ => by simp [psV0]
  | t + 1, f, m => by
    rw [List.ofFn_succ, psV0, psV0_ofFn lam t, Fin.sum_univ_succ]
    have e : ∀ k : Fin t, m + 1 + (k : ℕ) + 1 = m + ((k.succ : Fin (t + 1)) : ℕ) + 1 :=
      fun k ↦ by simp only [Fin.val_succ]; omega
    simp only [e, Fin.val_zero, Nat.add_zero]

/-- HAR of `psumG` starting at `ev2 M pw = ev2 M lam ^ m` (at `m = 0`, `pw = one`). -/
theorem hs_psumG0 {z : C2} (hz : z.val M = 0) (lam : C2) : ∀ (vs : List C2) (m : ℕ) (pw acc : C2),
    ev2 M pw = ev2 M lam ^ m →
    Hs c M (psumG z lam vs pw acc) fun r ↦ ev2 M r = ev2 M acc + psV0 (ev2 M lam) (vs.map (ev2 M)) m
  | [], _, _, _, _ => hs_pure (by simp [psV0])
  | v :: vs, m, pw, acc, hpw => by
    have hp1 : ev2 M pw * ev2 M lam = ev2 M lam ^ (m + 1) := by rw [hpw]; ring
    refine hs_bind (hs_g2Mul pw lam z) fun pw' hpw' ↦ hs_bind (hs_g2Mul pw' v acc) fun acc' hacc' ↦
      hs_mono (hs_psumG0 hz lam vs (m + 1) pw' acc' (by
        rw [ev2_mul hpw', ev2_of_zero hz, add_zero, hp1])) fun r hr ↦ ?_
    rw [hr, ev2_mul hacc', ev2_mul hpw', ev2_of_zero hz, add_zero, hp1]
    simp only [List.map_cons, psV0]
    ring

/-! ## 2. OOD-free WHIR glue gadgets (`claimGlueNoOodG`, `glueGWNoOod`) -/

/-- **OOD-free next-level claim** (for L1 -> L2 under H-PQ2):
`σ_fold + Σ_k λ^(k+1) · c_k` (drops the L1 OOD term `λ · y`). -/
def claimGlueNoOodG (σc : C2) (rc : List RndC) (lam : C2) (cs : List C2) : BM C2 :=
  foldsCG σc rc >>= fun σf ↦ g2Zero σc >>= fun z ↦ g2Const 1 z >>= fun one ↦
    psumG z lam cs one σf

theorem claimGlueNoOodHar (σc : C2) (rc : List RndC) (rs : List (Whir.Rnd E2)) (hr : RndsRep M rc rs)
    (lam : C2) (cs : List C2) {t : ℕ} (f : Fin t → E2) (hcs : cs.map (ev2 M) = List.ofFn f) :
    HsA c M (claimGlueNoOodG σc rc lam cs) fun r ↦
      ev2 M r = Whir.foldsC rs.length rs (ev2 M σc) + ∑ k : Fin t, (ev2 M lam) ^ ((k : ℕ) + 1) * f k := by
  refine hsA_of_hs (hs_bind (hs_foldsCG rc σc) fun σf hσf ↦ hs_bind (hs_g2Zero σc) fun z hz ↦
    hs_bind (hs_g2Const 1 z) fun one hone ↦
      hs_mono (hs_psumG0 hz lam cs 0 one σf (by
        show FE2.ringEquivE2 (one.val M) = _
        rw [hone, map_one, pow_zero])) fun s hs ↦ ?_)
  rw [hs, hσf rs hr, hcs, psV0_ofFn]
  simp only [Nat.zero_add]

/-- **OOD-free weight glue** (for L1 -> L2 under H-PQ2, evaluated directly at L2 point `y` of length `ν`):
`wGp rcP y + Σ_k λ^(k+1) · colL ν x_k y` (drops the L1 OOD term `λ · eq(z, y)`). -/
def glueGWNoOod (wGp : List RndC → List C2 → Cell → BM C2) (rcP : List RndC)
    (lam : C2) (ν : ℕ) (wss : List (List C2)) (y : List C2) (gate : Cell) : BM C2 :=
  wGp rcP y gate >>= fun pv ↦
  g2Zero lam >>= fun z ↦ g2Const 1 z >>= fun one ↦
  colsGW z one lam y ν wss one pv

theorem glueGWNoOodHar {ν nw t : ℕ} (hν : ν ≤ nw)
    (wGp : List RndC → List C2 → Cell → BM C2) (rcP : List RndC)
    (lam : C2) (xs : List Cell) (wss : List (List C2)) (fpos : Fin t → ℕ)
    (hws : WsRep M xs wss nw) (hps : xs.map (fun x ↦ kToNat (kv M x)) = List.ofFn fpos)
    (y : List C2) (wPrev : E2) (gate : Cell)
    (hwp : HsA c M (wGp rcP y gate) fun pv ↦ ev2 M pv = wPrev) :
    HsA c M (glueGWNoOod wGp rcP lam ν wss y gate) fun r ↦
      ev2 M r = wPrev + ∑ k : Fin t, (ev2 M lam) ^ ((k : ℕ) + 1) * Whir.colL ν (fpos k) (y.map (ev2 M)) := by
  unfold glueGWNoOod
  refine hsA_bind hwp fun pv hpv ↦
    hsA_bind (hsA_of_hs (hs_g2Zero lam)) fun z hz ↦
    hsA_bind (hsA_of_hs (hs_g2Const 1 z)) fun one hone ↦ ?_
  have hone' : ev2 M one = 1 := by
    show FE2.ringEquivE2 (one.val M) = 1
    rw [hone, map_one]
  refine hsA_mono (hsA_colsGW0 hz hone' lam y hν xs wss 0 one pv hws (by rw [hone', pow_zero]))
    fun r hr ↦ ?_
  rw [hr, hpv, hps, colsV0_ofFn]
  simp only [Nat.zero_add]

/-! ## 3. Level-1 H-PQ2 tail (`[.G 1, .D 159, .E 80, .B]` + query group + openings) -/

/-- Output of the L1 H-PQ2 tail: `hi` (`E(nh)`), the `nSmp` `(xi_t, alpha_t)` sample challenges,
the `nSmp` sample answers `v_t`, query positions `ps`, query batch scalar `lam`, opened leaf values `c`. -/
structure PQ2TailOutC where
  hi : List C2
  xi : List C2
  alpha : List C2
  v : List C2
  ps : List Cell
  lam : C2
  c : List C2

/-- Lane where the L1 H-PQ2 sample group `[.G gSmp, .D (2*nSmp-1), .E nSmp, .B]` begins,
right after `[.E nh, .B, .cap lvN, .B]`. -/
def pq2SmpAt (nh lvN a : ℕ) : ℕ := a + 2 * nh + 9 + 4 * 2 ^ lvN + 9

/-- Lane where the L1 query group `[.G gQ, .D (kq+1)]` begins, right after the sample group's `.B`. -/
def pq2QAt (nh lvN nSmp a : ℕ) : ℕ :=
  pq2SmpAt nh lvN a + 10 + 9 * (2 * nSmp - 1) + 2 * nSmp + 9

/-- Lane where L1's `open 1` begins (for `openRows lev wdI (pq2OpenAt ... - 4) t`). -/
def pq2TailOpenAt (nh lvN nSmp kq a : ℕ) : ℕ :=
  pq2QAt nh lvN nSmp a + 10 + 9 * (kq + 1)

/-- **L1 H-PQ2 tail gadget** (replaces `tailGen` at level 1): reads the high part `hi`,
extracts `nSmp` `(xi_t, alpha_t, v_t)` sample cells directly from the stream lanes
(matching `Lvm6PQ2Params17.s66PQ2`), runs `posG` on the query group, and `valsG` on `openRows`. -/
def tailPQ2SmpGen {kq : ℕ} (nh nSmp t : ℕ)
    (posG : (Fin (kq + 1) → C2) → Cell → BM (List Cell))
    (valsG : List C2 → List Cell → List (List (Option ℕ)) → Cell → BM (List C2))
    (lev : Level) (wdI lvN a : ℕ) (gate : Cell) : BM PQ2TailOutC :=
  let aSmp := pq2SmpAt nh lvN a
  let aq := pq2QAt nh lvN nSmp a
  let hi := (List.range nh).map fun j ↦ ld2 (a + 2 * j)
  let xi := (List.range nSmp).map fun j ↦ ansAt aSmp (2 * j)
  let alpha := (List.range nSmp).map fun j ↦ ansAt aSmp (2 * j + 1)
  let vs := (List.range nSmp).map fun j ↦ ld2 (aSmp + 10 + 9 * (2 * nSmp - 1) + 2 * j)
  posG (fun j ↦ ansAt aq j) gate >>= fun ps ↦
    valsG hi ps (openRows lev wdI (pq2TailOpenAt nh lvN nSmp kq a - 4) t) gate >>= fun cs ↦
      pure ⟨hi, xi, alpha, vs, ps, ansAt aq (kq + 1), cs⟩

/-- **Level-1 H-PQ2 generator** (`roundsGen` + `tailPQ2SmpGen` with shared `Ŵ` cells `valsGenW`). -/
def level1PQ2SmpGen {kq : ℕ} (ℓ nh nSmp t : ℕ)
    (posG : (Fin (kq + 1) → C2) → Cell → BM (List Cell))
    (valsG : List C2 → List Cell → List (List (Option ℕ)) → Cell → BM (List C2 × List (List C2)))
    (gF : ℕ) (lev : Level) (wdI lvN a : ℕ) (gate : Cell) :
    BM (List RndC × PQ2TailOutC × List (List C2)) :=
  let aTail := a + 27 * ℓ
  let aSmp := pq2SmpAt nh lvN aTail
  let aq := pq2QAt nh lvN nSmp aTail
  let hi := (List.range nh).map fun j ↦ ld2 (aTail + 2 * j)
  let xi := (List.range nSmp).map fun j ↦ ansAt aSmp (2 * j)
  let alpha := (List.range nSmp).map fun j ↦ ansAt aSmp (2 * j + 1)
  let vs := (List.range nSmp).map fun j ↦ ld2 (aSmp + 10 + 9 * (2 * nSmp - 1) + 2 * j)
  roundsGen gF ℓ a gate >>= fun rc ↦
    posG (fun j ↦ ansAt aq j) gate >>= fun ps ↦
      valsG hi ps (openRows lev wdI (pq2TailOpenAt nh lvN nSmp kq aTail - 4) t) gate >>= fun vw ↦
        pure (rc, ⟨hi, xi, alpha, vs, ps, ansAt aq (kq + 1), vw.1⟩, vw.2)

/-- Exact stream lane layout of the L1 H-PQ2 tail (`nh=4, lvN=1, nSmp=80, gSmp=1, gQ=16, kq=6`). -/
def layTailPQ2Smp (nh nSmp kq t : ℕ) (lev : Level) (wdI ht wd lvN gSmp gQ a : ℕ) : List OEv :=
  bl (layItems [.E nh] a) ++
  [.b (.d (a + 2 * nh) 0), .c ht wd, .b (.d (a + 2 * nh + 9 + 4 * 2 ^ lvN) 0)] ++
  bl (layItems [.G gSmp, .D (2 * nSmp - 1), .E nSmp, .B, .G gQ, .D (kq + 1)] (pq2SmpAt nh lvN a)) ++
  [.o (openRows lev wdI (pq2TailOpenAt nh lvN nSmp kq a - 4) t)]

#print axioms hsA_colsGW0
#print axioms hs_psumG0
#print axioms claimGlueNoOodHar
#print axioms glueGWNoOodHar

/-! ## 4. HAR Theorems connecting `tailPQ2SmpGen` / `level1PQ2SmpGen` to `HPQ2Core.tailPQ` & `HPQ2Rep.mid1PQ_17` -/

/-- Representation of `PQ2TailOutC` against `Whir.PQ.TailOutPQ`. -/
def PQ2TailRep {n t : ℕ} (M : Mem) (nSmp : ℕ) (hn : 1 ≤ nSmp) (o : PQ2TailOutC)
    (out : Lvm6.Whir.PQ.TailOutPQ E2 (2 * nSmp - 1) t n) : Prop :=
  o.hi.map (ev2 M) = out.hi ∧
  (∀ j : Fin nSmp, ev2 M (o.xi.getD j default) = out.s ⟨2 * j.1, by omega⟩) ∧
  (∀ j : Fin nSmp, ev2 M (o.alpha.getD j default) = out.s ⟨2 * j.1 + 1, by omega⟩) ∧
  o.v.map (ev2 M) = out.v ∧
  posOf M o.ps = List.ofFn (fun k : Fin t ↦ (out.ps k : ℕ)) ∧
  ev2 M o.lam = out.lam ∧
  o.c.map (ev2 M) = List.ofFn out.c

theorem layTailPQ2Smp_eq (nh nSmp kq t : ℕ) (lev : Level) (wdI ht wd lvN gSmp gQ a : ℕ) :
    layTailPQ2Smp nh nSmp kq t lev wdI ht wd lvN gSmp gQ a =
      bl (layItems [.E nh] a) ++
      ([.b (.d (a + 2 * nh) 0)] ++
       ([.c ht wd] ++
        ([.b (.d (a + 2 * nh + 9 + 4 * 2 ^ lvN) 0)] ++
         (bl (layItems [.G gSmp, .D (2 * nSmp - 1)] (pq2SmpAt nh lvN a)) ++
          (bl (layItems [.E nSmp] (pq2SmpAt nh lvN a + 10 + 9 * (2 * nSmp - 1))) ++
           ([.b (.d (pq2SmpAt nh lvN a + 10 + 9 * (2 * nSmp - 1) + 2 * nSmp) 0)] ++
            (bl (layItems [.G gQ, .D (kq + 1)] (pq2QAt nh lvN nSmp a)) ++
             ([.o (openRows lev wdI (pq2TailOpenAt nh lvN nSmp kq a - 4) t)] ++ [])))))))) := by
  simp only [layTailPQ2Smp, pq2SmpAt, pq2QAt, List.append_assoc, List.append_nil, List.cons_append]
  have hsplit : ([Lvm6.V.Item.G gSmp, .D (2 * nSmp - 1), .E nSmp, .B, .G gQ, .D (kq + 1)] : List Lvm6.Item) =
      [.G gSmp, .D (2 * nSmp - 1)] ++ ([.E nSmp] ++ ([.B] ++ [.G gQ, .D (kq + 1)])) := rfl
  rw [hsplit, layItems_append, layItems_append, layItems_append]
  simp only [bl_append, List.append_assoc, layEnd]
  rfl

theorem runsO_tailPQ2Smp {n n' m' : ℕ} (L : Lvm6.Whir.TailIface E2 n n' m') (M : Mem)
    (nSmp : ℕ) (hn : 1 ≤ nSmp)
    (ok : (Fin (2 * nSmp - 1 + 1) → E2) → Bool)
    (vals : List E2 → (Fin L.t → Fin n) → List (List K) → Fin L.t → E2)
    {ht wd i gSmp gQ : ℕ} (hgSmp : gSmp ≤ 64) (hgQ : gQ ≤ 64) (lev : Level) (wdI lvN a : ℕ)
    (ps : List Cell) (cs : List C2)
    (hok : ok (fun j ↦ ev2 M (ansAt (pq2SmpAt L.nh lvN a) j)) = true)
    (hps : posOf M ps = List.ofFn fun k ↦ (L.pos (fun j ↦ ev2 M (ansAt (pq2QAt L.nh lvN nSmp a) j)) k : ℕ))
    (hcs : ∀ p : Fin L.t → Fin n, posOf M ps = List.ofFn (fun k ↦ (p k : ℕ)) →
      cs.map (ev2 M) = List.ofFn (vals (((List.range L.nh).map fun j ↦ ld2 (a + 2 * j)).map (ev2 M)) p
        (rowsOf M (openRows lev wdI (pq2TailOpenAt L.nh lvN nSmp L.kq a - 4) L.t)))) :
    RunsO M (layTailPQ2Smp L.nh nSmp L.kq L.t lev wdI ht wd lvN gSmp gQ a)
      (Lvm6.Whir.PQ.tailPQ L Lvm6.Whir.chalE2 (2 * nSmp - 1) nSmp ht wd i gSmp gQ ok vals)
      (PQ2TailRep M nSmp hn ⟨(List.range L.nh).map fun j ↦ ld2 (a + 2 * j),
        (List.range nSmp).map fun j ↦ ansAt (pq2SmpAt L.nh lvN a) (2 * j),
        (List.range nSmp).map fun j ↦ ansAt (pq2SmpAt L.nh lvN a) (2 * j + 1),
        (List.range nSmp).map fun j ↦ ld2 (pq2SmpAt L.nh lvN a + 10 + 9 * (2 * nSmp - 1) + 2 * j),
        ps, ansAt (pq2QAt L.nh lvN nSmp a) (L.kq + 1), cs⟩) := by
  rw [layTailPQ2Smp_eq]
  unfold Lvm6.Whir.PQ.tailPQ
  refine runsO_bind (runsO_readFs M L.nh a) fun hi hhi ↦ runsO_bind (runsO_sep M _) fun _ _ ↦
    runsO_bind (runsO_commit M ht wd) fun _ _ ↦ runsO_bind (runsO_sep M _) fun _ _ ↦
    runsO_bind (runsO_ground M hgSmp (2 * nSmp - 1) _) fun sv hsv ↦ ?_
  have hsv' : Lvm6.Whir.gv sv = fun j : Fin (2 * nSmp - 1 + 1) ↦ ev2 M (ansAt (pq2SmpAt L.nh lvN a) j) := by
    funext j
    exact ground_ans hsv (j := j) (by omega)
  refine runsO_bind' (l₁ := []) rfl (runsO_require (by rw [hsv']; exact hok)) fun _ _ ↦
    runsO_bind (runsO_readFs M nSmp _) fun v hv ↦ runsO_bind (runsO_sep M _) fun _ _ ↦
    runsO_bind (runsO_ground M hgQ (L.kq + 1) _) fun qv hqv ↦
    runsO_bind (runsO_query M i _ _) fun rows hrows ↦ runsO_pure ?_
  have hq : (fun j : Fin (L.kq + 1) ↦ ev2 M (ansAt (pq2QAt L.nh lvN nSmp a) j)) =
      fun k : Fin (L.kq + 1) ↦ qv.getD k 0 := by
    funext j
    exact (ground_ans hqv (j := j) (by omega)).symm
  have hhi' : ((List.range L.nh).map fun j ↦ ld2 (a + 2 * j)).map (ev2 M) = hi := by
    rw [hhi, List.map_map]; rfl
  have hv' : ((List.range nSmp).map fun j ↦ ld2 (pq2SmpAt L.nh lvN a + 10 + 9 * (2 * nSmp - 1) + 2 * j)).map (ev2 M) = v := by
    rw [hv, List.map_map]; rfl
  refine ⟨hhi', fun j ↦ ?_, fun j ↦ ?_, hv', ?_, (ground_ans hqv le_rfl).symm, ?_⟩
  · dsimp only; rw [hsv', List.getD_eq_getElem _ _ (by simp [j.2]), List.getElem_map, List.getElem_range]
  · dsimp only; rw [hsv', List.getD_eq_getElem _ _ (by simp [j.2]), List.getElem_map, List.getElem_range]
  · show posOf M ps = List.ofFn fun k ↦ (Lvm6.Whir.qPos L qv k : ℕ)
    rw [hps, hq]; rfl
  · show cs.map (ev2 M) = List.ofFn (vals hi (Lvm6.Whir.qPos L qv) rows)
    rw [hcs (Lvm6.Whir.qPos L qv) (by rw [hps, hq]; rfl), hhi', hrows]

/-- **HAR of `tailPQ2SmpGen`** connecting to `HPQ2Core.tailPQ`. -/
theorem tailPQ2SmpHar {n n' m' : ℕ} (L : Lvm6.Whir.TailIface E2 n n' m')
    (nSmp : ℕ) (hn : 1 ≤ nSmp)
    (ok : (Fin (2 * nSmp - 1 + 1) → E2) → Bool)
    (vals : List E2 → (Fin L.t → Fin n) → List (List K) → Fin L.t → E2)
    (posG : (Fin (L.kq + 1) → C2) → Cell → BM (List Cell))
    (valsG : List C2 → List Cell → List (List (Option ℕ)) → Cell → BM (List C2))
    (hpos : PosOK L.pos posG) (hvals : ∀ c M, ValsAt c M vals valsG)
    {ht wd i gSmp gQ : ℕ} (hgSmp : gSmp ≤ 64) (hgQ : gQ ≤ 64) (lev : Level) (wdI lvN a : ℕ)
    (gate : Cell) (hgate : gate.val M = 1)
    (hok : ok (fun j ↦ ev2 M (ansAt (pq2SmpAt L.nh lvN a) j)) = true) :
    HsA c M (tailPQ2SmpGen L.nh nSmp L.t posG valsG lev wdI lvN a gate) fun o ↦
      RunsO M (layTailPQ2Smp L.nh nSmp L.kq L.t lev wdI ht wd lvN gSmp gQ a)
        (Lvm6.Whir.PQ.tailPQ L Lvm6.Whir.chalE2 (2 * nSmp - 1) nSmp ht wd i gSmp gQ ok vals)
        (PQ2TailRep M nSmp hn o) :=
  hsA_bind (hpos c M _ gate hgate) fun ps hps ↦
    hsA_bind (hvals c M _ ps _ gate hgate) fun cs hcs ↦
      hsA_pure (runsO_tailPQ2Smp L M nSmp hn ok vals hgSmp hgQ lev wdI lvN a ps cs hok hps hcs)

/-- **HAR of `level1PQ2SmpGen`** connecting to `roundsP >>= tailPQ` (used for `HPQ2Rep.mid1PQ_17` with shared `Ŵ` cells). -/
theorem level1PQ2SmpHar {n n' m' : ℕ} (L : Lvm6.Whir.TailIface E2 n n' m')
    (ℓ nSmp nw : ℕ) (hn : 1 ≤ nSmp)
    (ok : (Fin (2 * nSmp - 1 + 1) → E2) → Bool)
    (vals : List (Lvm6.Whir.Rnd E2) → List E2 → (Fin L.t → Fin n) → List (List K) → Fin L.t → E2)
    (posG : (Fin (L.kq + 1) → C2) → Cell → BM (List Cell))
    (valsG : List RndC → List C2 → List Cell → List (List (Option ℕ)) → Cell → BM (List C2 × List (List C2)))
    (hpos : PosOK L.pos posG)
    (hvals : ∀ (rc : List RndC) (hi : List C2) (ps : List Cell) (rows : List (List (Option ℕ))) (gate : Cell),
      gate.val M = 1 → HsA c M (valsG rc hi ps rows gate) fun o ↦
        WsRep M ps o.2 nw ∧ ∀ rs, RndsRep M rc rs → ∀ p : Fin L.t → Fin n,
          posOf M ps = List.ofFn (fun k ↦ (p k : ℕ)) →
          o.1.map (ev2 M) = List.ofFn (vals rs (hi.map (ev2 M)) p (rowsOf M rows)))
    {gF ht wd i gSmp gQ : ℕ} (hgF : gF ≤ 64) (hgSmp : gSmp ≤ 64) (hgQ : gQ ≤ 64)
    (lev : Level) (wdI lvN a : ℕ) (gate : Cell) (hgate : gate.val M = 1)
    (hok : ok (fun j ↦ ev2 M (ansAt (pq2SmpAt L.nh lvN (a + 27 * ℓ)) j)) = true) :
    HsA c M (level1PQ2SmpGen ℓ L.nh nSmp L.t posG (valsG (roundsCells ℓ a)) gF lev wdI lvN a gate) fun o ↦
      WsRep M o.2.1.ps o.2.2 nw ∧
      RunsO M (layRounds gF ℓ a ++ layTailPQ2Smp L.nh nSmp L.kq L.t lev wdI ht wd lvN gSmp gQ (a + 27 * ℓ))
        (Lvm6.Whir.roundsP Lvm6.Whir.chalE2 gF ℓ >>= fun rs ↦
          Lvm6.Whir.PQ.tailPQ L Lvm6.Whir.chalE2 (2 * nSmp - 1) nSmp ht wd i gSmp gQ ok (vals rs) >>= fun t ↦
            pure (rs, t))
        (fun res ↦ RndsRep M o.1 res.1 ∧ PQ2TailRep M nSmp hn o.2.1 res.2) := by
  unfold level1PQ2SmpGen
  rw [roundsGen_eq]
  refine hsA_bind (hsA_pure (P := fun rc ↦ rc = roundsCells ℓ a) rfl) fun rc hrc ↦ ?_
  subst hrc
  refine hsA_bind (hpos c M _ gate hgate) fun ps hps ↦
    hsA_bind (hvals (roundsCells ℓ a) _ ps _ gate hgate) fun vw ⟨hws, hcs⟩ ↦ hsA_pure ⟨hws, ?_⟩
  refine runsO_bind (runsO_roundsP M hgF ℓ a) fun rs hrs ↦ ?_
  refine runsO_bind' (l₂ := []) (List.append_nil _).symm
    (runsO_tailPQ2Smp L M nSmp hn ok (vals rs) hgSmp hgQ lev wdI lvN (a + 27 * ℓ) ps vw.1 hok hps (hcs rs hrs))
    fun t ht ↦ runsO_pure ⟨hrs, ht⟩

#print axioms tailPQ2SmpHar
#print axioms level1PQ2SmpHar

end Lvm6.QC.L1PQ2
