import G3R24RingHar

set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1000000

namespace Lvm6.Node.T24

open LeanVM.Parameters
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Har Lvm.Q2 Lvm.E2V Lvm6.QK

theorem ringPhase_runs24 {c : Ctx} {M : Mem} (svT svS vs : List C2) (a : ℕ) :
    HsA c M (ringPhaseGen24 svT svS vs a) fun o ↦ ∀ (sl : List SliceClaim) (st : List StackClaim6),
      ringOK P17T24 sl → st.length + 2 ≤ P17T24.J₀ →
      QC.RunsO M (QC.layRing6 17 a) (V.T24N.ringPhase24 P17T24 sl st) fun out ↦
        sl.map (fun cl ↦ List.ofFn cl.s) = [svT.map (ev2 M), svS.map (ev2 M)] →
          st.map (·.2) = vs.map (ev2 M) → RingPhRep24 sl st M o out := by
  intro p hh ha sl st hok _
  exact ringPhaseHar24 P17T24 sl st hok svT svS vs a c M p hh ha

open V.T24N (ringPhase24)

theorem lev0_hsA24 {c : Ctx} {M : Mem} (I : Dep.Inp) (B : ℕ) (gate : Cell) (hg : gate.val M = 1) :
    HsA c M (levCall24 I B 0 gate) fun o ↦
      QC.RunsO M (QC.layRounds 10 6 (I.aL 0) ++ QC.layTail 6 17 19 117 (P17T24.lvl 0) (QC.wdOf 0) Whir.mid0.ht
          Whir.mid0.wd (P17T24.lvl 1).lv Whir.mid0.gO Whir.mid0.gQ (I.aL 0 + 27 * 6))
        (Whir.levelP Whir.chalE2 Whir.mid0.L Whir.mid0.g Whir.mid0.gO Whir.mid0.gQ Whir.mid0.ht Whir.mid0.wd
          Whir.mid0.i 6 Whir.mid0.vals)
        fun out ↦ QC.LevelRep M (o.1, o.2.1) out ∧ QC.WsRep M o.2.1.ps o.2.2 19 :=
  lev_hsA Whir.mid0 _ _ 19 (QC.posE2Har (Dep.bOf B 0) 20 6 19 117 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num))
    (fun c M rc rs h ↦ QC.valsGenW_ok true 20 6 18 (by norm_num) 117 c M rc rs h)
    (show 10 ≤ 64 by norm_num) (show 16 ≤ 64 by norm_num) (show 14 ≤ 64 by norm_num) _ _ _ _ gate hg

/-- Level 1 of the deployed circuit (`levCall … 1`) runs `mid1`'s `levelP`. -/
theorem lev1_hsA24 {c : Ctx} {M : Mem} (I : Dep.Inp) (B : ℕ) (gate : Cell) (hg : gate.val M = 1) :
    HsA c M (levCall24 I B 1 gate) fun o ↦
      QC.RunsO M (QC.layRounds 10 4 (I.aL 1) ++ QC.layTail 4 13 7 56 (P17T24.lvl 1) (QC.wdOf 1) Whir.mid1.ht
          Whir.mid1.wd (P17T24.lvl 2).lv Whir.mid1.gO Whir.mid1.gQ (I.aL 1 + 27 * 4))
        (Whir.levelP Whir.chalE2 Whir.mid1.L Whir.mid1.g Whir.mid1.gO Whir.mid1.gQ Whir.mid1.ht Whir.mid1.wd
          Whir.mid1.i 4 Whir.mid1.vals)
        fun out ↦ QC.LevelRep M (o.1, o.2.1) out ∧ QC.WsRep M o.2.1.ps o.2.2 15 :=
  lev_hsA Whir.mid1 _ _ 15 (QC.posE2Har (Dep.bOf B 1) 18 7 7 56 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num))
    (fun c M rc rs h ↦ QC.valsGenW_ok false 18 4 14 (by norm_num) 56 c M rc rs h)
    (show 10 ≤ 64 by norm_num) (show 16 ≤ 64 by norm_num) (show 18 ≤ 64 by norm_num) _ _ _ _ gate hg

/-- Level 2 of the deployed circuit (`levCall … 2`) runs `mid2`'s `levelP`. -/
theorem lev2_hsA24 {c : Ctx} {M : Mem} (I : Dep.Inp) (B : ℕ) (gate : Cell) (hg : gate.val M = 1) :
    HsA c M (levCall24 I B 2 gate) fun o ↦
      QC.RunsO M (QC.layRounds 10 4 (I.aL 2) ++ QC.layTail 4 9 3 28 (P17T24.lvl 2) (QC.wdOf 2) Whir.mid2.ht
          Whir.mid2.wd (P17T24.lvl 3).lv Whir.mid2.gO Whir.mid2.gQ (I.aL 2 + 27 * 4))
        (Whir.levelP Whir.chalE2 Whir.mid2.L Whir.mid2.g Whir.mid2.gO Whir.mid2.gQ Whir.mid2.ht Whir.mid2.wd
          Whir.mid2.i 4 Whir.mid2.vals)
        fun out ↦ QC.LevelRep M (o.1, o.2.1) out ∧ QC.WsRep M o.2.1.ps o.2.2 11 :=
  lev_hsA Whir.mid2 _ _ 11 (QC.posE2Har (Dep.bOf B 2) 18 7 3 28 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num))
    (fun c M rc rs h ↦ QC.valsGenW_ok false 18 4 10 (by norm_num) 28 c M rc rs h)
    (show 10 ≤ 64 by norm_num) (show 16 ≤ 64 by norm_num) (show 20 ≤ 64 by norm_num) _ _ _ _ gate hg

/-- Level 3 of the deployed circuit (`levCall … 3`) runs `mid3`'s `levelP`. -/
theorem lev3_hsA24 {c : Ctx} {M : Mem} (I : Dep.Inp) (B : ℕ) (gate : Cell) (hg : gate.val M = 1) :
    HsA c M (levCall24 I B 3 gate) fun o ↦
      QC.RunsO M (QC.layRounds 10 4 (I.aL 3) ++ QC.layTail 4 5 3 28 (P17T24.lvl 3) (QC.wdOf 3) Whir.mid3.ht
          Whir.mid3.wd (P17T24.lvl 4).lv Whir.mid3.gO Whir.mid3.gQ (I.aL 3 + 27 * 4))
        (Whir.levelP Whir.chalE2 Whir.mid3.L Whir.mid3.g Whir.mid3.gO Whir.mid3.gQ Whir.mid3.ht Whir.mid3.wd
          Whir.mid3.i 4 Whir.mid3.vals)
        fun out ↦ QC.LevelRep M (o.1, o.2.1) out ∧ QC.WsRep M o.2.1.ps o.2.2 7 :=
  lev_hsA Whir.mid3 _ _ 7 (QC.posE2Har (Dep.bOf B 3) 15 8 3 28 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num))
    (fun c M rc rs h ↦ QC.valsGenW_ok false 15 4 6 (by norm_num) 28 c M rc rs h)
    (show 10 ≤ 64 by norm_num) (show 13 ≤ 64 by norm_num) (show 12 ≤ 64 by norm_num) _ _ _ _ gate hg

theorem ccG_tail24 {c : Ctx} {M : Mem} (I : Dep.Inp) (B : ℕ) (gate : Cell) (hg : gate.val M = 1) :
    HsA c M (ccGI24 I B gate) fun _ ↦ ∃ (rp : QC.RingPhC) (l0 l1 l2 l3 : List QC.RndC × QC.TailOutC ×
        List (List C2)) (s1 s2 s3 s4 : C2),
      (∀ (sl : List SliceClaim) (st : List StackClaim6), ringOK P17T24 sl → st.length + 2 ≤ P17T24.J₀ →
        QC.RunsO M (QC.layRing6 17 I.aRing) (ringPhase24 P17T24 sl st) fun out ↦
          sl.map (fun c ↦ List.ofFn c.s) = [I.svT.map (ev2 M), I.svS.map (ev2 M)] →
            st.map (·.2) = I.vs.map (ev2 M) → RingPhRep24 sl st M rp out) ∧
      QC.RunsO M (QC.layRounds 10 6 (I.aL 0) ++ QC.layTail 6 17 19 117 (P17T24.lvl 0) (QC.wdOf 0) Whir.mid0.ht Whir.mid0.wd (P17T24.lvl 1).lv Whir.mid0.gO Whir.mid0.gQ (I.aL 0 + 27 * 6))
        (Whir.levelP Whir.chalE2 Whir.mid0.L Whir.mid0.g Whir.mid0.gO Whir.mid0.gQ Whir.mid0.ht Whir.mid0.wd Whir.mid0.i 6 Whir.mid0.vals)
        (fun out ↦ QC.LevelRep M (l0.1, l0.2.1) out ∧ QC.WsRep M l0.2.1.ps l0.2.2 19) ∧ l0.1.length = 6 ∧
      QC.RunsO M (QC.layRounds 10 4 (I.aL 1) ++ QC.layTail 4 13 7 56 (P17T24.lvl 1) (QC.wdOf 1) Whir.mid1.ht Whir.mid1.wd (P17T24.lvl 2).lv Whir.mid1.gO Whir.mid1.gQ (I.aL 1 + 27 * 4))
        (Whir.levelP Whir.chalE2 Whir.mid1.L Whir.mid1.g Whir.mid1.gO Whir.mid1.gQ Whir.mid1.ht Whir.mid1.wd Whir.mid1.i 4 Whir.mid1.vals)
        (fun out ↦ QC.LevelRep M (l1.1, l1.2.1) out ∧ QC.WsRep M l1.2.1.ps l1.2.2 15) ∧ l1.1.length = 4 ∧
      QC.RunsO M (QC.layRounds 10 4 (I.aL 2) ++ QC.layTail 4 9 3 28 (P17T24.lvl 2) (QC.wdOf 2) Whir.mid2.ht Whir.mid2.wd (P17T24.lvl 3).lv Whir.mid2.gO Whir.mid2.gQ (I.aL 2 + 27 * 4))
        (Whir.levelP Whir.chalE2 Whir.mid2.L Whir.mid2.g Whir.mid2.gO Whir.mid2.gQ Whir.mid2.ht Whir.mid2.wd Whir.mid2.i 4 Whir.mid2.vals)
        (fun out ↦ QC.LevelRep M (l2.1, l2.2.1) out ∧ QC.WsRep M l2.2.1.ps l2.2.2 11) ∧ l2.1.length = 4 ∧
      QC.RunsO M (QC.layRounds 10 4 (I.aL 3) ++ QC.layTail 4 5 3 28 (P17T24.lvl 3) (QC.wdOf 3) Whir.mid3.ht Whir.mid3.wd (P17T24.lvl 4).lv Whir.mid3.gO Whir.mid3.gQ (I.aL 3 + 27 * 4))
        (Whir.levelP Whir.chalE2 Whir.mid3.L Whir.mid3.g Whir.mid3.gO Whir.mid3.gQ Whir.mid3.ht Whir.mid3.wd Whir.mid3.i 4 Whir.mid3.vals)
        (fun out ↦ QC.LevelRep M (l3.1, l3.2.1) out ∧ QC.WsRep M l3.2.1.ps l3.2.2 7) ∧ l3.1.length = 4 ∧
      GlueStep (ko := 17) (t := 117) (n := 2 ^ 20) M rp.val s1 l0.1 l0.2.1 ∧
      GlueStep (ko := 13) (t := 56) (n := 2 ^ 18) M s1 s2 l1.1 l1.2.1 ∧
      GlueStep (ko := 9) (t := 28) (n := 2 ^ 18) M s2 s3 l2.1 l2.2.1 ∧
      GlueStep (ko := 5) (t := 28) (n := 2 ^ 15) M s3 s4 l3.1 l3.2.1 ∧
      ∀ (cs : List Ring.Claim) (Pre : Mem → Prop) (lam : E2),
        List.Forall₂ (fun G cl ↦ QC.ClaimAt Pre cl G) (claimGs24 I rp) cs → (∀ M, Pre M → ev2 M rp.lam = lam) →
        Whir.MA 24 (fun y ↦ (Ring.batch lam cs).1 (y.drop 6 ++ y.take 6)) →
        ∀ (rs0 rs1 rs2 rs3 : List (Whir.Rnd E2)) (o0 : Whir.TailOut E2 17 117 (2 ^ 20))
          (o1 : Whir.TailOut E2 13 56 (2 ^ 18)) (o2 : Whir.TailOut E2 9 28 (2 ^ 18))
          (o3 : Whir.TailOut E2 5 28 (2 ^ 15)), rs0.length = 6 → rs1.length = 4 → rs2.length = 4 →
          rs3.length = 4 → ∀ σ : E2,
          QC.RunsO M (QC.layFin (2 ^ 2 + 4) 2 29 2 (P17T24.lvl 4) 32 10 10 2 4 (I.aL 4))
            (Whir.ladP Whir.chalE2 (.fin Whir.finD) (QC.wFin lam cs rs0 rs1 rs2 rs3 o0 o1 o2 o3) σ)
            fun out ↦ (Pre M ∧ QC.LevRep M l0.1 l1.1 l2.1 l3.1 rs0 rs1 rs2 rs3 l0.2.1 l1.2.1 l2.2.1 l3.2.1 o0 o1 o2
              o3 l0.2.2 l1.2.2 l2.2.2 l3.2.2) → ev2 M s4 = σ → out = true := by
  unfold ccGI24
  refine hsA_bind (ringPhase_runs24 I.svT I.svS I.vs I.aRing) fun rp hrp ↦ ?_
  refine hsA_bind (hsA_and (lev0_hsA24 I B gate hg) (levelGenW_len (c := c) _ _ _ _ _ _ _ _ _ _ _ gate)) fun l0 h0 ↦ ?_
  refine hsA_bind (hsA_and (lev1_hsA24 I B gate hg) (levelGenW_len (c := c) _ _ _ _ _ _ _ _ _ _ _ gate)) fun l1 h1 ↦ ?_
  refine hsA_bind (hsA_and (lev2_hsA24 I B gate hg) (levelGenW_len (c := c) _ _ _ _ _ _ _ _ _ _ _ gate)) fun l2 h2 ↦ ?_
  refine hsA_bind (hsA_and (lev3_hsA24 I B gate hg) (levelGenW_len (c := c) _ _ _ _ _ _ _ _ _ _ _ gate)) fun l3 h3 ↦ ?_
  refine hsA_bind (glue_hsA (ko := 17) (t := 117) (n := 2 ^ 20) rp.val l0.1 l0.2.1) fun s1 g1 ↦ ?_
  refine hsA_bind (glue_hsA (ko := 13) (t := 56) (n := 2 ^ 18) s1 l1.1 l1.2.1) fun s2 g2 ↦ ?_
  refine hsA_bind (glue_hsA (ko := 9) (t := 28) (n := 2 ^ 18) s2 l2.1 l2.2.1) fun s3 g3 ↦ ?_
  refine hsA_bind (glue_hsA (ko := 5) (t := 28) (n := 2 ^ 15) s3 l3.1 l3.2.1) fun s4 g4 ↦ ?_
  refine hsA_bind (QC.hsA_pi fun cs ↦ QC.hsA_pi fun Pre ↦ QC.hsA_pi fun lam ↦ QC.hsA_pi fun hGs ↦
    QC.hsA_pi fun hlc ↦ QC.hsA_pi fun hma ↦ fin_hsA (Dep.bOf B 4) cs (claimGs24 I rp) lam rp.lam Pre hGs hlc
      hma l0.1 l1.1 l2.1 l3.1 l0.2.1 l1.2.1 l2.2.1 l3.2.1 l0.2.2 l1.2.2 l2.2.2 l3.2.2 (P17T24.lvl 4) 32 (I.aL 4) s4
      gate hg) fun _ hf ↦ hsA_pure ⟨rp, l0, l1, l2, l3, s1, s2, s3, s4, hrp, h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, g1, g2, g3, g4, hf⟩

#print axioms ccG_tail24

end Lvm6.Node.T24
