-- H19 circuit replay. Based on #229 Lvm6QCFinB, Lvm6NodeWFin and Lvm6NodeTailO.
import R15CC
import R15Ladder
import Lvm6NodeTailO
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000
namespace Lvm6.H19.Ladder
open Lvm6.QC
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK

variable {c : Ctx} {M : Mem}
def At24 (Pre : Mem → Prop) (cl : Ring.Claim) (G : List C2 → Cell → BM C2) : Prop :=
  ∀ (c : Ctx) (M : Mem), Pre M → ∀ (x : List C2) (gate : Cell), gate.val M = 1 → x.length = 24 →
    HsA c M (G x gate) fun o ↦ ev2 M o = cl.1 (x.map (ev2 M))
open Lvm6.Node Lvm6.Node.R14
def WBatchStmt (G : List (List C2 → Cell → BM C2) → C2 → List RndC → List C2 → Cell → BM C2) :
    Prop :=
  ∀ (cs : List Ring.Claim) (Gs : List (List C2 → Cell → BM C2)) (lam : E2) (lc : C2)
    (Pre : Mem → Prop), List.Forall₂ (fun G cl ↦ At24 Pre cl G) Gs cs →
    (∀ M, Pre M → ev2 M lc = lam) →
    Whir.MA 24 (fun y ↦ (Ring.batch lam cs).1 (y.drop 7 ++ y.take 7)) →
    WAt Pre (Whir.H19.w₀ (Ring.batch lam cs)) (G Gs lc)
theorem hsA_mapClaims {Pre : Mem → Prop} (hP : Pre M) (x : List C2) {gate : Cell}
    (hg : gate.val M = 1) (hx : x.length = 24) : ∀ {Gs : List (List C2 → Cell → BM C2)} {cs : List Ring.Claim},
    List.Forall₂ (fun G cl ↦ At24 Pre cl G) Gs cs →
    HsA c M (mapB (fun G ↦ G x gate) Gs) fun ws ↦ ws.map (ev2 M) = cs.map fun cl ↦ cl.1 (x.map (ev2 M))
  | [], [], _ => hsA_pure rfl
  | _ :: _, _ :: _, List.Forall₂.cons h1 h2 =>
    hsA_bind (h1 c M hP x gate hg hx) fun w hw ↦ hsA_bind (hsA_mapClaims hP x hg hx h2) fun ws hws ↦
      hsA_pure (by rw [List.map_cons, List.map_cons, hw, hws])
theorem wBatchHar : WBatchStmt wBatchG := by
  intro cs Gs lam lc Pre hGs hlc hma c M hP rc rs hr hl τ hτ gate hgate
  unfold wBatchG
  refine hsA_bind (hsA_mapClaims hP _ hgate (by rw [List.length_append, List.length_map, hr.length_eq, hl, show τ.length = 17 from hτ]) hGs) fun ws hws ↦
    hsA_bind (hsA_of_hs (hs_g2Zero lc)) fun z hz ↦ hsA_of_hs (hs_mono (hs_hornerG hz lc ws)
      fun o ho ↦ ?_)
  have hα : (rs.map (·.α)).length = 7 := by rw [List.length_map, hl]
  have hma' : Whir.MA ((rs.map (·.α)).length + 17) (Whir.H19.w₀ (Ring.batch lam cs)).2 := by
    rw [hα]
    exact MA_ofFn_getD 24 _ hma
  rw [wFolds_snd 7 rs _ hl, foldsT_MA _ _ 17 hma']
  have hτ' : τ.length = 17 := hτ
  have hpad : Whir.padD ((rs.map (·.α)) ++ τ.map (ev2 M)) = (rs.map (·.α)) ++ τ.map (ev2 M) :=
    padD_self (by rw [List.length_append, hα, List.length_map, hτ'])
  show ev2 M o = (Ring.batch lam cs).1 ((Whir.padD ((rs.map (·.α)) ++ τ.map (ev2 M))).drop 7 ++
    (Whir.padD ((rs.map (·.α)) ++ τ.map (ev2 M))).take 7)
  rw [hpad, List.drop_left' hα, List.take_left' hα]
  have hx : (τ ++ rc.map (·.α)).map (ev2 M) = τ.map (ev2 M) ++ rs.map (·.α) := by
    rw [List.map_append, rndsRep_alpha hr]
  have hd := dotF_powersF lam (cs.map fun cl ↦ cl.1 (τ.map (ev2 M) ++ rs.map (·.α)))
  rw [List.length_map] at hd
  show ev2 M o = dotF (powersF lam cs.length) (cs.map fun cl ↦ cl.1 (τ.map (ev2 M) ++ rs.map (·.α)))
  rw [hd, ← hx, ← hws, ← hlc M hP]
  show FE2.toE2 (o.val M) = _
  rw [ho, toE2_polyEvalF, List.map_map]
  rfl
/-- The glued weight of `P17` (W1's ladder: `wGlueE` per level over `w₀`). -/
noncomputable def wFin (lam : E2) (cs : List Ring.Claim) (rs0 rs1 rs2 : List (Whir.Rnd E2))
    (o0 : Whir.TailOut E2 16 114 (2 ^ 19)) (o1 : Whir.TailOut E2 12 78 (2 ^ 16))
    (o2 : Whir.TailOut E2 8 40 (2 ^ 15)) : Whir.WtE.Wt (0 + 4) :=

  Whir.wGlueE 5 4 8 40 15 (Whir.wFolds Whir.WtE 4 rs2
    (Whir.wGlueE 9 4 12 78 16 (Whir.wFolds Whir.WtE 4 rs1
      (Whir.wGlueE 13 4 16 114 19 (Whir.wFolds Whir.WtE 7 rs0 (Whir.H19.w₀ (Ring.batch lam cs))) o0)) o1)) o2

/-- What the four levels' cells represent. -/
def LevRep (M : Mem) (rc0 rc1 rc2 : List RndC) (rs0 rs1 rs2 : List (Whir.Rnd E2))
    (oc0 oc1 oc2 : TailOutC) (o0 : Whir.TailOut E2 16 114 (2 ^ 19)) (o1 : Whir.TailOut E2 12 78 (2 ^ 16))
    (o2 : Whir.TailOut E2 8 40 (2 ^ 15))
    (wss0 wss1 wss2 : List (List C2)) : Prop :=
  (RndsRep M rc0 rs0 ∧ TailRep M oc0 o0 ∧ WsRep M oc0.ps wss0 18) ∧
    (RndsRep M rc1 rs1 ∧ TailRep M oc1 o1 ∧ WsRep M oc1.ps wss1 14) ∧
    (RndsRep M rc2 rs2 ∧ TailRep M oc2 o2 ∧ WsRep M oc2.ps wss2 10)


/-- **The final level's weight cell at `P17`**: `WAt` of the glued weight. -/
theorem wFinG_at (cs : List Ring.Claim) (Gs : List (List C2 → Cell → BM C2)) (lam : E2) (lc : C2)
    (Pre : Mem → Prop) (hGs : List.Forall₂ (fun G cl ↦ At24 Pre cl G) Gs cs)
    (hlc : ∀ M, Pre M → ev2 M lc = lam)
    (hma : Whir.MA 24 (fun y ↦ (Ring.batch lam cs).1 (y.drop 7 ++ y.take 7)))
    (rc0 rc1 rc2 : List RndC) (rs0 rs1 rs2 : List (Whir.Rnd E2)) (oc0 oc1 oc2 : TailOutC)
    (o0 : Whir.TailOut E2 16 114 (2 ^ 19)) (o1 : Whir.TailOut E2 12 78 (2 ^ 16))
    (o2 : Whir.TailOut E2 8 40 (2 ^ 15))
    (wss0 wss1 wss2 : List (List C2))
    (hl0 : rs0.length = 7) (hl1 : rs1.length = 4) (hl2 : rs2.length = 4) :
    WAt (fun M ↦ Pre M ∧ LevRep M rc0 rc1 rc2 rs0 rs1 rs2 oc0 oc1 oc2 o0 o1 o2 wss0 wss1 wss2)
      (wFin lam cs rs0 rs1 rs2 o0 o1 o2)
      (wFinG Gs lc rc0 rc1 rc2 oc0 oc1 oc2 wss0 wss1 wss2) := by
  have h0 := wBatchHar cs Gs lam lc Pre hGs hlc hma
  have hw0 : Whir.wokE 17 7 (Whir.H19.w₀ (Ring.batch lam cs)) := ⟨rfl, MA_ofFn_getD 24 _ hma⟩
  have g0 := glueHarW 13 4 16 114 19 7 18 (by norm_num) (by norm_num) _ Pre _ hw0 h0 rc0 rs0 oc0 o0 wss0 hl0
  have hw1 := Whir.hglue_E (κ' := 13) (ℓ' := 4) (by norm_num) _ hw0 rs0 o0
  have g1 := glueHarW 9 4 12 78 16 4 14 (by norm_num) (by norm_num) _ _ _ hw1 g0 rc1 rs1 oc1 o1 wss1 hl1
  have hw2 := Whir.hglue_E (κ' := 9) (ℓ' := 4) (by norm_num) _ hw1 rs1 o1
  have g2 := glueHarW 5 4 8 40 15 4 10 (by norm_num) (by norm_num) _ _ _ hw2 g1 rc2 rs2 oc2 o2 wss2 hl2


  intro c M hP
  exact g2 c M ⟨⟨⟨hP.1, hP.2.1⟩, hP.2.2.1⟩, hP.2.2.2⟩

/-- **CC-8 at `finD` with the glued weight cell**: the final level's generator re-executes `finP` at
`finE2 5 4 13 3 31 9`, and on memories with `Pre` and the levels' representations where `σc` holds `σ`, it
returns `true`. -/
theorem finG_har (B : ℕ) (cs : List Ring.Claim) (Gs : List (List C2 → Cell → BM C2)) (lam : E2) (lc : C2)
    (Pre : Mem → Prop) (hGs : List.Forall₂ (fun G cl ↦ At24 Pre cl G) Gs cs)
    (hlc : ∀ M, Pre M → ev2 M lc = lam)
    (hma : Whir.MA 24 (fun y ↦ (Ring.batch lam cs).1 (y.drop 7 ++ y.take 7)))
    (rc0 rc1 rc2 : List RndC) (rs0 rs1 rs2 : List (Whir.Rnd E2)) (oc0 oc1 oc2 : TailOutC)
    (o0 : Whir.TailOut E2 16 114 (2 ^ 19)) (o1 : Whir.TailOut E2 12 78 (2 ^ 16))
    (o2 : Whir.TailOut E2 8 40 (2 ^ 15))
    (wss0 wss1 wss2 : List (List C2))
    (hl0 : rs0.length = 7) (hl1 : rs1.length = 4) (hl2 : rs2.length = 4)
    (g gq gT i : ℕ) (hg : g ≤ 64) (hgq : gq ≤ 64) (hgT : gT ≤ 64) (lev : Level) (wdI a : ℕ) (σ : E2) (σc : C2)
    (gate : Cell) :
    HarO gate (finGen (2 ^ 5 + 4) 31 (posGen B 13 9 3 31) (fun rc ↦ fvGen 13 4 5 rc) (fpGen 5 4)
        (wFinG Gs lc rc0 rc1 rc2 oc0 oc1 oc2 wss0 wss1 wss2) g gT 5 4 lev wdI a σc gate)
      (Whir.finP Whir.WtE Whir.chalE2 (Whir.finE2 5 4 13 3 31 9 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)) g gq i 4
        (Whir.fvE false 13 4 (by norm_num)) (Whir.chkE gT 5) (wFin lam cs rs0 rs1 rs2 o0 o1 o2) σ)
      (layFin (2 ^ 5 + 4) 3 31 5 lev wdI g gq gT 4 a)
      fun M _ out ↦ (Pre M ∧ LevRep M rc0 rc1 rc2 rs0 rs1 rs2 oc0 oc1 oc2 o0 o1 o2 wss0 wss1 wss2
        ) → ev2 M σc = σ → out = true :=
  finHarE B 5 4 13 3 31 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) _ _ _ (wFinG_at cs Gs lam lc Pre hGs hlc hma rc0 rc1 rc2 rs0 rs1 rs2 oc0 oc1 oc2
      o0 o1 o2 wss0 wss1 wss2 hl0 hl1 hl2) rfl g gq gT i hg hgq hgT lev wdI a σ σc gate
theorem ladP_finD (w : Whir.WtE.Wt (0 + 4)) (σ : E2) :
    Whir.ladP Whir.chalE2 (.fin Whir.H19.finD) w σ =
      Whir.finP Whir.WtE Whir.chalE2 (Whir.finE2 5 4 13 3 31 9 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)) 10 13 3 4
        (Whir.fvE false 13 4 (by norm_num)) (Whir.chkE 2 5) w σ := rfl

/-! ## The final level at a memory -/

/-- **NODE3's `finG_har` at a memory**: where the final level's rows and assertions hold, it re-executes
`finD` (`ladP`'s last step) with the glued weight `wFin`, for every rounds and interface outputs. -/
theorem fin_hsA {c : Ctx} {M : Mem} (B : ℕ) (cs : List Ring.Claim) (Gs : List (List C2 → Cell → BM C2))
    (lam : E2) (lc : C2) (Pre : Mem → Prop) (hGs : List.Forall₂ (fun G cl ↦ At24 Pre cl G) Gs cs)
    (hlc : ∀ M, Pre M → ev2 M lc = lam)
    (hma : Whir.MA 24 (fun y ↦ (Ring.batch lam cs).1 (y.drop 7 ++ y.take 7)))
    (rc0 rc1 rc2 : List QC.RndC) (oc0 oc1 oc2 : QC.TailOutC) (wss0 wss1 wss2 : List (List C2))
    (lev : Level) (wdI a : ℕ) (σc : C2) (gate : Cell) (hg : gate.val M = 1) :
    HsA c M (QC.finGen (2 ^ 5 + 4) 31 (QC.posGen B 13 9 3 31) (fun rc ↦ QC.fvGen 13 4 5 rc) (QC.fpGen 5 4)
        (QC.wFinG Gs lc rc0 rc1 rc2 oc0 oc1 oc2 wss0 wss1 wss2) 10 2 5 4 lev wdI a σc gate)
      fun _ ↦ ∀ (rs0 rs1 rs2 : List (Whir.Rnd E2)) (o0 : Whir.TailOut E2 16 114 (2 ^ 19))
        (o1 : Whir.TailOut E2 12 78 (2 ^ 16)) (o2 : Whir.TailOut E2 8 40 (2 ^ 15))
       , rs0.length = 7 → rs1.length = 4 → rs2.length = 4 →
        ∀ σ : E2,
        QC.RunsO M (QC.layFin (2 ^ 5 + 4) 3 31 5 lev wdI 10 13 2 4 a)
          (Whir.ladP Whir.chalE2 (.fin Whir.H19.finD) (wFin lam cs rs0 rs1 rs2 o0 o1 o2) σ)
          fun out ↦ (Pre M ∧ LevRep M rc0 rc1 rc2 rs0 rs1 rs2 oc0 oc1 oc2 o0 o1 o2 wss0 wss1
            wss2) → ev2 M σc = σ → out = true := by
  refine QC.hsA_pi fun rs0 ↦ QC.hsA_pi fun rs1 ↦ QC.hsA_pi fun rs2 ↦ QC.hsA_pi fun o0 ↦
    QC.hsA_pi fun o1 ↦ QC.hsA_pi fun o2 ↦ QC.hsA_pi fun hl0 ↦ QC.hsA_pi fun hl1 ↦
    QC.hsA_pi fun hl2 ↦ QC.hsA_pi fun σ ↦ ?_
  rw [ladP_finD]
  exact finG_har B cs Gs lam lc Pre hGs hlc hma rc0 rc1 rc2 rs0 rs1 rs2 oc0 oc1 oc2 o0 o1 o2
    wss0 wss1 wss2 hl0 hl1 hl2 10 13 2 3 (by norm_num) (by norm_num) (by norm_num) lev wdI a σ σc gate
    c M hg


set_option maxRecDepth 8000 in
/-- **The opening runs to `true`** on the levels' slots and the final level's, for the batch of `cs` at `λ`. -/
theorem whir_runsO {M : Mem} (lam : E2) (cs : List Ring.Claim) (Pre : Mem → Prop) (hPre : Pre M)
    (rc0 rc1 rc2 : List QC.RndC) (oc0 oc1 oc2 : QC.TailOutC) (wss0 wss1 wss2 : List (List C2))
    (hr0 : rc0.length = 7) (hr1 : rc1.length = 4) (hr2 : rc2.length = 4)
    (lay0 lay1 lay2 layF : List QC.OEv)
    (h0 : QC.RunsO M lay0 (Whir.levelP Whir.chalE2 Whir.H19.mid0.L Whir.H19.mid0.g Whir.H19.mid0.gO Whir.H19.mid0.gQ Whir.H19.mid0.ht
      Whir.H19.mid0.wd Whir.H19.mid0.i 7 Whir.H19.mid0.vals) fun out ↦ QC.LevelRep M (rc0, oc0) out ∧ QC.WsRep M oc0.ps wss0 18)
    (h1 : QC.RunsO M lay1 (Whir.levelP Whir.chalE2 Whir.H19.mid1.L Whir.H19.mid1.g Whir.H19.mid1.gO Whir.H19.mid1.gQ Whir.H19.mid1.ht
      Whir.H19.mid1.wd Whir.H19.mid1.i 4 Whir.H19.mid1.vals) fun out ↦ QC.LevelRep M (rc1, oc1) out ∧ QC.WsRep M oc1.ps wss1 14)
    (h2 : QC.RunsO M lay2 (Whir.levelP Whir.chalE2 Whir.H19.mid2.L Whir.H19.mid2.g Whir.H19.mid2.gO Whir.H19.mid2.gQ Whir.H19.mid2.ht
      Whir.H19.mid2.wd Whir.H19.mid2.i 4 Whir.H19.mid2.vals) fun out ↦ QC.LevelRep M (rc2, oc2) out ∧ QC.WsRep M oc2.ps wss2 10)


    (s0 s1 s2 s3 : C2) (hs0 : ev2 M s0 = (Ring.batch lam cs).2)
    (g0 : GlueStep (ko := 16) (t := 114) (n := 2 ^ 19) M s0 s1 rc0 oc0)
    (g1 : GlueStep (ko := 12) (t := 78) (n := 2 ^ 16) M s1 s2 rc1 oc1)
    (g2 : GlueStep (ko := 8) (t := 40) (n := 2 ^ 15) M s2 s3 rc2 oc2)

    (hF : ∀ (rs0 rs1 rs2 : List (Whir.Rnd E2)) (o0 : Whir.TailOut E2 16 114 (2 ^ 19))
        (o1 : Whir.TailOut E2 12 78 (2 ^ 16)) (o2 : Whir.TailOut E2 8 40 (2 ^ 15))
       , rs0.length = 7 → rs1.length = 4 → rs2.length = 4 →
        ∀ σ : E2,
        QC.RunsO M layF
          (Whir.ladP Whir.chalE2 (.fin Whir.H19.finD) (wFin lam cs rs0 rs1 rs2 o0 o1 o2) σ)
          fun out ↦ (Pre M ∧ LevRep M rc0 rc1 rc2 rs0 rs1 rs2 oc0 oc1 oc2 o0 o1 o2 wss0 wss1
            wss2) → ev2 M s3 = σ → out = true) :
    QC.RunsO M (lay0 ++ (lay1 ++ (lay2 ++ layF))) (Whir.H19.whirP (Ring.batch lam cs))
      fun b ↦ b = true := by
  show QC.RunsO M _ (Whir.ladP Whir.chalE2 (.mid Whir.H19.mid0 _) _ _) _
  rw [ladP_mid_eq]
  refine QC.runsO_bind h0 fun ro0 hro0 ↦ ?_
  rw [ladP_mid_eq]
  refine QC.runsO_bind h1 fun ro1 hro1 ↦ ?_
  rw [ladP_mid_eq]
  refine QC.runsO_bind h2 fun ro2 hro2 ↦ ?_


  obtain ⟨⟨r0, t0⟩, w0⟩ := hro0
  obtain ⟨⟨r1, t1⟩, w1⟩ := hro1
  obtain ⟨⟨r2, t2⟩, w2⟩ := hro2

  have l0 : ro0.1.length = 7 := r0.length_eq.symm.trans hr0
  have l1 : ro1.1.length = 4 := r1.length_eq.symm.trans hr1
  have l2 : ro2.1.length = 4 := r2.length_eq.symm.trans hr2

  refine QC.runsO_mono (hF ro0.1 ro1.1 ro2.1 ro0.2 ro1.2 ro2.2 l0 l1 l2 _) fun b hb ↦
    hb ⟨hPre, ⟨r0, t0, w0⟩, ⟨r1, t1, w1⟩, ⟨r2, t2, w2⟩⟩ ?_
  rw [g2 _ _ r2 t2, g1 _ _ r1 t1, g0 _ _ r0 t0, hs0, l0, l1, l2]
  rfl
/-- Level 0 of the deployed circuit (`levCall … 0`) runs `mid0`'s `levelP`. -/
theorem lev0_hsA {c : Ctx} {M : Mem} (I : Dep.Inp) (B : ℕ) (gate : Cell) (hg : gate.val M = 1) :
    HsA c M (levCall24 I B 0 gate) fun o ↦
      QC.RunsO M (QC.layRounds 10 7 (I.aL 0) ++ QC.layTail 7 16 18 114 (P17T24.lvl 0) (wdOf14 0) Whir.H19.mid0.ht
          Whir.H19.mid0.wd (P17T24.lvl 1).lv Whir.H19.mid0.gO Whir.H19.mid0.gQ (I.aL 0 + 27 * 7))
        (Whir.levelP Whir.chalE2 Whir.H19.mid0.L Whir.H19.mid0.g Whir.H19.mid0.gO Whir.H19.mid0.gQ Whir.H19.mid0.ht Whir.H19.mid0.wd
          Whir.H19.mid0.i 7 Whir.H19.mid0.vals)
        fun out ↦ QC.LevelRep M (o.1, o.2.1) out ∧ QC.WsRep M o.2.1.ps o.2.2 18 :=
  lev_hsA Whir.H19.mid0 _ _ 18 (QC.posE2Har (bOf14 B 0) 19 6 18 114 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num))
    (fun c M rc rs h ↦ valsGenW14_ok true 19 7 17 (by norm_num) 114 c M rc rs h)
    (show 10 ≤ 64 by norm_num) (show 14 ≤ 64 by norm_num) (show 16 ≤ 64 by norm_num) _ _ _ _ gate hg

/-- Level 1 of the deployed circuit (`levCall … 1`) runs `mid1`'s `levelP`. -/
theorem lev1_hsA {c : Ctx} {M : Mem} (I : Dep.Inp) (B : ℕ) (gate : Cell) (hg : gate.val M = 1) :
    HsA c M (levCall24 I B 1 gate) fun o ↦
      QC.RunsO M (QC.layRounds 10 4 (I.aL 1) ++ QC.layTail 4 12 9 78 (P17T24.lvl 1) (wdOf14 1) Whir.H19.mid1.ht
          Whir.H19.mid1.wd (P17T24.lvl 2).lv Whir.H19.mid1.gO Whir.H19.mid1.gQ (I.aL 1 + 27 * 4))
        (Whir.levelP Whir.chalE2 Whir.H19.mid1.L Whir.H19.mid1.g Whir.H19.mid1.gO Whir.H19.mid1.gQ Whir.H19.mid1.ht Whir.H19.mid1.wd
          Whir.H19.mid1.i 4 Whir.H19.mid1.vals)
        fun out ↦ QC.LevelRep M (o.1, o.2.1) out ∧ QC.WsRep M o.2.1.ps o.2.2 14 :=
  lev_hsA Whir.H19.mid1 _ _ 14 (QC.posE2Har (bOf14 B 1) 16 8 9 78 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num))
    (fun c M rc rs h ↦ valsGenW14_ok false 16 4 13 (by norm_num) 78 c M rc rs h)
    (show 10 ≤ 64 by norm_num) (show 14 ≤ 64 by norm_num) (show 15 ≤ 64 by norm_num) _ _ _ _ gate hg

/-- Level 2 of the deployed circuit (`levCall … 2`) runs `mid2`'s `levelP`. -/
theorem lev2_hsA {c : Ctx} {M : Mem} (I : Dep.Inp) (B : ℕ) (gate : Cell) (hg : gate.val M = 1) :
    HsA c M (levCall24 I B 2 gate) fun o ↦
      QC.RunsO M (QC.layRounds 10 4 (I.aL 2) ++ QC.layTail 4 8 4 40 (P17T24.lvl 2) (wdOf14 2) Whir.H19.mid2.ht
          Whir.H19.mid2.wd (P17T24.lvl 3).lv Whir.H19.mid2.gO Whir.H19.mid2.gQ (I.aL 2 + 27 * 4))
        (Whir.levelP Whir.chalE2 Whir.H19.mid2.L Whir.H19.mid2.g Whir.H19.mid2.gO Whir.H19.mid2.gQ Whir.H19.mid2.ht Whir.H19.mid2.wd
          Whir.H19.mid2.i 4 Whir.H19.mid2.vals)
        fun out ↦ QC.LevelRep M (o.1, o.2.1) out ∧ QC.WsRep M o.2.1.ps o.2.2 10 :=
  lev_hsA Whir.H19.mid2 _ _ 10 (QC.posE2Har (bOf14 B 2) 15 8 4 40 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num))
    (fun c M rc rs h ↦ valsGenW14_ok false 15 4 9 (by norm_num) 40 c M rc rs h)
    (show 10 ≤ 64 by norm_num) (show 14 ≤ 64 by norm_num) (show 14 ≤ 64 by norm_num) _ _ _ _ gate hg

#print axioms wBatchHar
#print axioms wFinG_at
#print axioms fin_hsA
#print axioms whir_runsO
#print axioms lev0_hsA
#print axioms lev1_hsA
#print axioms lev2_hsA
open RecursionFast Lvm.Replay
theorem qn_finD (F : List Ev → ℕ × List ℕ) (E : List Ev) (hF : ∀ l, qcount l = 0 →
      F (E ++ l) = (3, List.ofFn fun k ↦ (Whir.fPos Whir.H19.finD.Fv (lastS (E ++ l) (3 + 1)) k : ℕ)))
    (w : Whir.WtE.Wt (0 + 4)) (σ : E2) : QN F (Whir.ladP Whir.chalE2 (.fin Whir.H19.finD) w σ) E := by
  rw [Whir.ladP]
  unfold Whir.finP
  refine qn_bind_noq (Whir.follows_roundsP 10 4) (no_opn_rounds _) fun l1 _ _ c1 ↦ ?_
  refine qn_bind_noq (Whir.follows_readFs 36) (no_opn_replicate_rd _) fun l2 _ _ c2 ↦ ?_
  refine qn_bind (qn_of_follows F (Whir.follows_grp 13 3) (no_opn_grp _) _) fun l3 qv h3 ↦ ?_
  obtain ⟨x, cs, rfl, hcs, rfl⟩ := grp6_after (g := 13) (k := 3) h3
  refine qn_bind (qn_query ?_) fun _ _ _ ↦ qn_ite
    (fun _ ↦ qn_of_follows F (Whir.follows_sumP 2 _ _ 5 [] _) (no_opn_sum 5) _) fun _ ↦ qn_fail _
  have h := hF (l1 ++ l2 ++ Ev.read x :: cs.map Ev.sample)
    (by simp only [qcount_append, c1, c2, qcount_grp])
  have hl := lastS_grp (E ++ l1 ++ l2) x cs
  simp only [List.append_assoc] at h hl ⊢
  rw [h, ← hcs, hl]
  rfl
noncomputable def posAt19 : ℕ → List Ev → List ℕ
  | 0, E => List.ofFn fun k ↦ (Whir.qPos Whir.H19.mid0.L (lastS E (Whir.H19.mid0.L.kq + 2)) k : ℕ)
  | 1, E => List.ofFn fun k ↦ (Whir.qPos Whir.H19.mid1.L (lastS E (Whir.H19.mid1.L.kq + 2)) k : ℕ)
  | 2, E => List.ofFn fun k ↦ (Whir.qPos Whir.H19.mid2.L (lastS E (Whir.H19.mid2.L.kq + 2)) k : ℕ)
  | _, E => List.ofFn fun k ↦ (Whir.fPos Whir.H19.finD.Fv (lastS E (3 + 1)) k : ℕ)

/-- **What the `j`-th opening asks for**: commitment `j` (`j` openings before it) at level `j`'s positions
of the draws just before it. -/
noncomputable def FDep19 (E : List Ev) : ℕ × List ℕ := (qcount E, posAt19 (qcount E) E)

/-- **Every query node of the deployed opening asks for `FDep19`** (any weight and claim). -/
theorem qn_whirP (w : Whir.WtE.Wt (0 + 7)) (σ : E2) : QN FDep19 (Whir.ladP Whir.chalE2 Whir.H19.ladD w σ) [] := by
  refine qn_mid Whir.H19.mid0 _ FDep19 [] (fun l hl ↦ ?_) (fun l1 w1 σ1 h1 ↦ ?_) w σ
  · simp only [FDep19, List.nil_append, hl]
    rfl
  refine qn_mid Whir.H19.mid1 _ FDep19 _ (fun l hl ↦ ?_) (fun l2 w2 σ2 h2 ↦ ?_) w1 σ1
  · simp only [FDep19, List.nil_append, qcount_append, h1, hl]
    rfl
  refine qn_mid Whir.H19.mid2 _ FDep19 _ (fun l hl ↦ ?_) (fun l3 w3 σ3 h3 ↦ ?_) w2 σ2
  · simp only [FDep19, List.nil_append, qcount_append, h1, h2, hl]
    rfl
  refine qn_finD FDep19 _ (fun l hl ↦ ?_) w3 σ3
  simp only [FDep19, List.nil_append, qcount_append, h1, h2, h3, hl]
  rfl

/-- **The opening's `(i, ps)` agreement**: V1's openings that carry `FDep19` agree with `whirP`'s queries. -/
theorem qAgree_whirP (cl : (List E2 → E2) × E2) {vo : List V.Val} (h : RowsF FDep19 [] vo) :
    QAgree (Whir.H19.whirP cl) vo :=
  qAgree_of_qn FDep19 _ vo [] (qn_whirP _ _) h
theorem whir_afterV {M : Mem} {lay : List QC.OEv} {cl : StackClaim6}
    (h : QC.RunsO M lay (Whir.H19.whirP cl) fun b ↦ b = true) (hp : QC.PowLayO M lay) {vo : List V.Val}
    (he : QC.OEvMatch M lay (vo.map toEv)) (hq : RowsF FDep19 [] vo) :
    afterV (Whir.H19.whirP cl) vo = some (.ret true) := by
  obtain ⟨out, h1, rfl⟩ := afterV_of_runsO_q h hp he (qAgree_whirP cl hq)
  exact h1
#print axioms whir_afterV
end Lvm6.H19.Ladder
