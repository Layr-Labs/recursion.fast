import InnerNodePlan
import Lvm6Inner4Whir4Ext

set_option autoImplicit false

namespace Lvm6.Inner4Ary.Node

open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol hiding Digest
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V Lvm.QSig Lvm.QLink
open Lvm.Bits Lvm.BitsTab Lvm.Wots Lvm.KSponge
open Lvm6 Lvm6.Q Lvm6.QK Lvm6.QC Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Node.Asm Lvm6.Node.BitsS
open Lvm6.Ty (TInst6 WiringRelE NoE3 wiringRelE_iff)
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Rel Lvm6.Inner4Ary.Phases
open Lvm6.Inner4Ary.Link4 Lvm6.Inner4Ary.SpD8 Lvm6.Inner4Ary.Ty2 Lvm6.Inner4Ary.Whir4Ext
open scoped NNReal ENNReal


/-! ## 4. Circuit HARs & `afterV` Replay for `Leaf4` (`b = 0`) and `Pure4` (`b ∈ {1, 2}`) -/

/-! ### 4.1. Primitive `Runs` / `afterV` Bridges (`drawN`, `draws4E2`, `commit4`, `ring4`, `roundsPT`) -/

private theorem afterV_commit (ht wd : ℕ) :
    afterV (VerifierProgram.readCommitment ht wd) [.cap ht wd] = some (.ret ()) := by
  simp [afterV, VerifierProgram.readCommitment]

private theorem afterV_query (i : ℕ) (ps : List ℕ) (rows : List (List K)) :
    afterV (VerifierProgram.queryOpenings i ps) [.rows i ps rows] = some (.ret rows) := by
  simp [afterV, VerifierProgram.queryOpenings]

private theorem afterV_of_runsO_bl {β : Type} {M : Mem} {lay : List LEv} {p : VerifierProgram β} {P : β → Prop}
    (h : RunsO M (bl lay) p P) (hp : PowLay M lay) {vs : List V.Val} (hn : NoRows vs)
    (he : EvMatch M lay (vs.map toEv)) : ∃ out, afterV p vs = some (.ret out) ∧ P out := by
  obtain ⟨out, h1, h2⟩ := h (powLayO_bl.mpr hp) _ (oevMatch_bl.mpr he)
  exact ⟨out, afterV_of_after p vs hn h1, h2⟩

/-- `drawN n (fun cs => .ret (cs.map e2OfE))` runs on `layItems [.D n] a` returning `draws M a n`. -/
theorem runs_drawN_ret (M : Mem) : ∀ (n a : ℕ),
    Runs M (layItems [.D n] a) (Lvm6.drawN n (fun cs => VerifierProgram.ret (cs.map e2OfE)))
      (· = draws M a n) := by
  have haux : ∀ (n a : ℕ) (pre : List E),
      Runs M (layItems [.D n] a) (Lvm6.drawN n (fun cs => VerifierProgram.ret ((pre ++ cs).map e2OfE)))
        (· = pre.map e2OfE ++ draws M a n) := by
    intro n
    induction n with
    | zero =>
      intro a pre _ evs he
      cases he
      exact ⟨(pre ++ []).map e2OfE, rfl, by simp [draws]⟩
    | succ n ih =>
      intro a pre hpw evs he
      simp only [layItems, List.append_nil, List.range_succ_eq_map, List.map_cons, List.map_map,
        Nat.mul_zero, Nat.add_zero] at he hpw
      cases he with
      | cons h0 hrest =>
        rename_i ev evs'
        cases ev with
        | sample c =>
          have hc : e2OfE c = ev2 M (ld2 a) := by
            show (⟨c.limb 0, c.limb 1⟩ : E2) = ⟨lk M a, lk M (a + 1)⟩
            rw [h0.1, h0.2.1]
          have hlay : (List.map ((fun j => LEv.d (a + 9 * j) 0) ∘ Nat.succ) (List.range n)) =
              layItems [.D n] (a + 9) := by
            simp only [layItems, List.append_nil, List.map_map, Function.comp_def]
            exact List.map_congr_left fun j _ => by congr 1; omega
          rw [hlay] at hrest
          have hpw' : PowLay M (layItems [.D n] (a + 9)) := fun x g hx => by
            rw [← hlay] at hx; exact hpw x g (List.mem_cons_of_mem _ hx)
          obtain ⟨out, hout, hEq⟩ := ih (a + 9) (pre ++ [c]) hpw' evs' hrest
          have heqF : (fun cs => VerifierProgram.ret (((pre ++ [c]) ++ cs).map e2OfE)) =
              (fun cs => VerifierProgram.ret ((pre ++ c :: cs).map e2OfE)) := by
            funext cs; simp [List.append_assoc]
          rw [heqF] at hout
          refine ⟨out, hout, ?_⟩
          rw [hEq, List.map_append, List.map_singleton, hc, List.append_assoc, List.singleton_append]
          congr 1
          simp only [draws, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.mul_zero, Nat.add_zero]
          congr 1
          exact List.map_congr_left fun j _ => by simp only [Function.comp_def]; congr 2; omega
        | _ => exact absurd h0 (by simp [EvM])
  intro n a
  simpa using haux n a []

theorem runs_draws4E2 (M : Mem) (k a : ℕ) :
    Runs M (layItems [.D (k + 1)] a) (draws4E2 k) (· = draws M a (k + 1)) := by
  rw [draws4E2_eq_drawN]
  exact runs_drawN_ret M (k + 1) a

theorem roundsPT_eq_roundsP4 (g : ℕ) (hg : g ≤ 64) : ∀ n,
    Lvm6.Whir.roundsPT Lvm6.Whir.chalE2T (2 ^ (64 - g)) n =
      Lvm6.Whir.roundsP Lvm6.Whir.chalE2 g n
  | 0 => rfl
  | n + 1 => by
    unfold Lvm6.Whir.roundsPT Lvm6.Whir.roundsP
      Lvm6.Whir.roundPT Lvm6.Whir.roundP
    rw [roundsPT_eq_roundsP4 g hg n, Lvm6.Whir.chalE2T_toChal,
      show Lvm6.Whir.chalE2T.grpT (2 ^ (64 - g)) 1 = Lvm6.Whir.chalE2.grp g 1 from
        Lvm6.grp6T_two_pow hg 1]

/-- Commit phase `afterV`: `[.cap 22 wd]` + plain `[.D 42, .E 2]` -> `commit4 wd`. -/
theorem commit4_afterV {M : Mem} (wd a : ℕ) {vc1 : List V.Val}
    (hp : PowLay M (layItems [.D 42, .E 2] a)) (hn : NoRows vc1)
    (he : EvMatch M (layItems [.D 42, .E 2] a) (vc1.map toEv)) :
    afterV (commit4 wd) (.cap 22 wd :: vc1) =
      some (.ret [(fun pt => eqPt ((draws M a 42).take 21) pt, ev2 M (ld2 (a + 9 * 42))),
                  (fun pt => eqPt ((draws M a 42).drop 21) pt, ev2 M (ld2 (a + 9 * 42 + 2)))]) := by
  have hlay : layItems [.D 42, .E 2] a =
      layItems [.D 42] a ++ (layItems [.E 1] (a + 9 * 42) ++ (layItems [.E 1] (a + 9 * 42 + 2) ++ [])) := by
    simp only [layItems, List.append_nil, List.append_assoc, List.range_succ, List.range_zero,
      List.nil_append, List.map_append, List.map_singleton, List.cons_append]
    rfl
  have hR : Runs M (layItems [.D 42, .E 2] a)
      (draws4E2 41 >>= fun zv => e2Read >>= fun y1 => e2Read >>= fun y2 =>
        pure [(fun pt => eqPt (zv.take 21) pt, y1), (fun pt => eqPt (zv.drop 21) pt, y2)])
      (· = [(fun pt => eqPt ((draws M a 42).take 21) pt, ev2 M (ld2 (a + 9 * 42))),
            (fun pt => eqPt ((draws M a 42).drop 21) pt, ev2 M (ld2 (a + 9 * 42 + 2)))]) := by
    rw [hlay]
    refine runs_bind (runs_draws4E2 M 41 a) fun zv hzv =>
      runs_bind (runs_e2Read' M (a + 9 * 42)) fun y1 hy1 =>
        runs_bind (runs_e2Read' M (a + 9 * 42 + 2)) fun y2 hy2 =>
          runs_pure (by rw [hzv, hy1, hy2])
  obtain ⟨out, hout, hEq⟩ := afterV_of_runs hR hp hn he
  subst hEq
  have hcap : afterV (VerifierProgram.readCommitment 22 wd) [.cap 22 wd] = some (.ret ()) :=
    afterV_commit 22 wd
  unfold commit4
  rw [show V.Val.cap 22 wd :: vc1 = [.cap 22 wd] ++ vc1 from rfl, afterV_bind_append _ hcap vc1]
  exact hout

/-! ### 4.2. Single-Slice Ring HAR (`ringPhaseLeafGen_har`) & `ccPreL_ok` -/

theorem placeLeafC_map {α β : Type} (f : α → β) (rt : α) (st : List α) :
    (Lvm6.Leaf.Dep.placeLeafC rt st).map f = Lvm6.Leaf.Dep.placeLeafC (f rt) (st.map f) := by
  simp [Lvm6.Leaf.Dep.placeLeafC, List.map_append, List.map_take, List.map_drop]

theorem placeLeafC_eq_whir (rt : StackClaim6) (st : List StackClaim6) :
    Lvm6.Leaf.Dep.placeLeafC rt st = Whir4Ext.placeLeafC rt st := rfl

theorem runsO_ring4 (M : Mem) {g : ℕ} (hg : g ≤ 64) (sl : SliceClaim) (st : List StackClaim6)
    (sv vs : List C2) (a : ℕ) (v : C2)
    (hv : List.ofFn sl.s = sv.map (ev2 M) → st.map (·.2) = vs.map (ev2 M) →
      ev2 M v = (claimOf4 sl st
        (((Lvm6.Leaf.Dep.ringLeafCells (a + 9) v).ft.map (ev2 M),
          (Lvm6.Leaf.Dep.ringLeafCells (a + 9) v).gt.map (ev2 M)),
         ev2 M (Lvm6.Leaf.Dep.ringLeafCells (a + 9) v).lam)).2) :
    RunsO M (bl (layItems [.B, .G g, .D 16] a)) (ring4 g sl st)
      (fun out => List.ofFn sl.s = sv.map (ev2 M) → st.map (·.2) = vs.map (ev2 M) →
        out = claimOf4 sl st
          (((Lvm6.Leaf.Dep.ringLeafCells (a + 9) v).ft.map (ev2 M),
            (Lvm6.Leaf.Dep.ringLeafCells (a + 9) v).gt.map (ev2 M)),
           ev2 M (Lvm6.Leaf.Dep.ringLeafCells (a + 9) v).lam) ∧ ev2 M v = out.2) := by
  intro hpw
  have e : bl (layItems [.B, .G g, .D 16] a) =
      [.b (.d a 0)] ++ ([.b (.k (a + 9))] ++
        (([.b (.d (a + 9 + 1) g)] ++
          (bl ((List.range 16).map fun i => LEv.d (a + 9 + 10 + 9 * i) 0) ++ [])) ++ ([] ++ []))) := by
    simp [layItems, layEnd, bl]
  have hpow : kToNat (lk M (a + 9 + 1 + 2)) < 2 ^ (64 - g) :=
    hpw (a + 9 + 1) g (by rw [e]; simp)
  rw [e] at hpw ⊢
  have hS : RunsO M ([.b (.d (a + 9 + 1) g)] ++
      (bl ((List.range 16).map fun i => LEv.d (a + 9 + 10 + 9 * i) 0) ++ []))
      (VerifierProgram.sampleChallenges 17)
      (fun cs => cs.map e2OfE = ev2 M (ld2 (a + 9 + 1)) :: draws M (a + 9 + 10) 16 ∧
        powOK g (cs.headD 0)) := by
    show RunsO M _ (VerifierProgram.sampleChallenge >>= fun x =>
      VerifierProgram.sampleChallenges 16 >>= fun xs => pure (x :: xs)) _
    refine runsO_bind (runsO_sample M (a + 9 + 1) g) fun x hx =>
      runsO_bind (runsO_samples M 16 (a + 9 + 10)) fun xs hxs =>
        runsO_pure ⟨by rw [List.map_cons, hx.1, hxs], ?_⟩
    rw [List.headD_cons, powOK_iff_lane2 hg, hx.2]
    exact hpow
  unfold ring4 ringBody4
  refine runsO_bind (runsO_sep M a) (fun _ _ =>
    runsO_bind (p := VerifierProgram.readScalar) (runsO_readScalar M (a + 9)) fun _ _ =>
      runsO_bind (p := VerifierProgram.sampleChallenges 17) hS fun cs hcs =>
        runsO_bind (runsO_require hcs.2) fun _ _ => runsO_pure ?_) hpw
  intro h1 h2
  have hO : ringOut4 cs = (((Lvm6.Leaf.Dep.ringLeafCells (a + 9) v).ft.map (ev2 M),
      (Lvm6.Leaf.Dep.ringLeafCells (a + 9) v).gt.map (ev2 M)),
      ev2 M (Lvm6.Leaf.Dep.ringLeafCells (a + 9) v).lam) := by
    have b0 := ans_slice hcs.1 0 8 (by omega)
    have b1 := ans_slice hcs.1 8 8 (by omega)
    simp only [List.drop_zero, Nat.zero_add] at b0
    simp only [ringOut4, Lvm6.Leaf.Dep.ringLeafCells, List.map_map, Function.comp_def, b0, b1]
    rw [ground_ansE hcs.1 (j := 16) (by omega)]
  rw [hO]
  exact ⟨rfl, hv h1 h2⟩

/-- **HAR of 1-slice `ringPhaseLeafGen`**: matches `ring4 g sl st` on `[.B, .G g, .D 16]`. -/
theorem ringPhaseLeafGen_har {c : Ctx} {M : Mem} {g : ℕ} (hg : g ≤ 64)
    (sl : SliceClaim) (st : List StackClaim6) (sv vs : List C2) (a : ℕ) (gate : Cell) :
    HsA c M (Lvm6.Leaf.Dep.ringPhaseLeafGen g sv vs a gate) fun rp =>
      RunsO M (bl (layItems [.B, .G g, .D 16] a)) (ring4 g sl st)
        (fun out => List.ofFn sl.s = sv.map (ev2 M) → st.map (·.2) = vs.map (ev2 M) →
          out = claimOf4 sl st ((rp.ft.map (ev2 M), rp.gt.map (ev2 M)), ev2 M rp.lam) ∧
            ev2 M rp.val = out.2) := by
  dsimp only [Lvm6.Leaf.Dep.ringPhaseLeafGen]
  refine hsA_of_hs (hs_bind (hs_g2Zero _) fun z hz =>
    hs_bind (hs_g2Const (FE2.ofK FK.x) _) fun x hx =>
      hs_bind (tgt_ev2 hz hx sv _ _) fun tT hT =>
        hs_bind (hs_hornerG hz _ (Lvm6.Leaf.Dep.placeLeafC tT vs)) fun v hv => hs_pure ?_)
  refine runsO_ring4 M hg sl st sv vs a v fun h1 h2 => ?_
  simp only [claimOf4, Lvm6.Ring.batch]
  rw [← placeLeafC_eq_whir, placeLeafC_map, ← List.length_map (f := fun c : StackClaim6 => c.2),
    placeLeafC_map, dotF_powersF, h2]
  simp only [Lvm6.ringOf, Lvm6.Ring.ringClaim, h1]
  dsimp only [Lvm6.Leaf.Dep.ringLeafCells] at hT ⊢
  rw [← hT, ← placeLeafC_map]
  show FE2.toE2 (v.val M) = _
  rw [hv, toE2_polyEvalF, ← Lvm6.QC.map_ev2]
  rfl

/-- **`ccPreL` HAR**: computes `z = 0`, `one = 1`, and the 4 tree claim values `dd[m] + eqAtF ρ 0 * δ[m]`. -/
theorem hs_ccPreL {c : Ctx} {M : Mem} (t : TreeOutC) :
    Hs c M (Lvm6.Leaf.Dep.ccPreL t) fun pr =>
      pr.1.val M = 0 ∧ ev2 M pr.2.1 = 1 ∧
      pr.2.2.map (ev2 M) = (List.range 4).map fun m =>
        (t.dd.map (ev2 M)).getD m 0 + eqAtF (t.ρ.map (ev2 M)) 0 * kF (kv M (t.δ.getD m pr.1.re)) := by
  unfold Lvm6.Leaf.Dep.ccPreL
  refine hs_bind (hs_g2Zero _) fun z hz =>
    hs_bind (hs_g2Const 1 z) fun one hone => ?_
  have hz2 : ev2 M z = 0 := Lvm6.QC.ev2_of_zero hz
  have hone2 : ev2 M one = 1 := ev2_one' hone
  have hzk : kv M z.re = 0 := kv_re_zero hz2
  refine hs_bind (hs_eqAtG hz hone2 t.ρ 0) fun e he =>
    hs_bind (hs_mapB_eq (g := fun m => (t.dd.map (ev2 M)).getD m 0 +
        eqAtF (t.ρ.map (ev2 M)) 0 * kF (kv M (t.δ.getD m z.re))) (List.range 4) fun m _ =>
      hs_mono (hs2_mul e ⟨t.δ.getD m z.re, z.re⟩ (t.dd.getD m z)) fun r hr => by
        rw [hr, he, Lvm6.QC.ev2_getD hz2, ev2_mk, hzk, add_comm]; rfl) fun tv htv => hs_pure ⟨hz, hone2, htv⟩

/-! ### 4.3. 4-ary Level-0 Value Gadgets (`valsGenW128Tree96_ok`, `valsGenW128N98_ok`) & `fpGenHorner10_5_ok` -/

private theorem ev2_laneCN {M : Mem} {zk : Cell} (hzk : kv M zk = 0) (N : ℕ)
    (r : List (Option ℕ)) (s : ℕ) :
    ev2 M (laneCN N zk r s) = algebraMap K E2 ((r.map (lw M)).getD (N - 1 - s) 0) := by
  rw [laneCN, ev2_mk, kv_entC hzk, hzk, getD_rowsOf]; rfl

theorem hs_valAtW128Tree96 {c : Ctx} {M : Mem} {z one : C2} (hz : ev2 M z = 0) (hone : ev2 M one = 1)
    (k : List C2 × List C2) (κ : ℕ) (hk : ConstsOK M z (max (κ + 1) 7) k)
    {rc : List RndC} {rs : List (Lvm6.Whir.Rnd E2)} (hrep : RndsRep M rc rs)
    (hi : List C2) (pc : Cell) (r : List (Option ℕ)) :
    Hs c M (valAtW128Tree96 z one k κ rc hi pc r) fun o =>
      (ev2 M o.1, o.2.map (ev2 M)) =
        (foldN (algebraMap K E2 (kv M pc)) 7 rs (lane4KTree96 (r.map (lw M))) 0 -
            (Lvm6.Whir.highF κ 7 (hi.map (ev2 M))).eval (algebraMap K E2 (kv M pc)),
         (List.range (max (κ + 1) 7)).map fun i => algebraMap K E2 (LeanVM.Protocol.Whir.normVanishingAt i (kv M pc))) := by
  have hzk := kv_re_zero hz
  have hx : ev2 M ⟨pc, z.re⟩ = algebraMap K E2 (kv M pc) := by rw [ev2_mk, hzk]; rfl
  have hx0 : ev2 M ⟨pc, z.re⟩ = algebraMap K E2 (LeanVM.Protocol.Whir.vanishingAt 0 (kv M pc)) := by
    rw [hx, vanishingAt_zero_idx]
  have hn1 : 0 + (max (κ + 1) 7 - 1) ≤ max (κ + 1) 7 := by omega
  unfold valAtW128Tree96
  refine hs_bind (hs_vChain hz k.1 _ (fun i hi' => (hk i hi').1) (kv M pc) _ 0 _ hn1 hx0) fun ws hws =>
    hs_bind (hs2_mapB _ (fun i => algebraMap K E2 (LeanVM.Protocol.Whir.normVanishingAt i (kv M pc))) _
      fun i hi' => hs_nStep hz i _ _ _ (hk i (List.mem_range.mp hi')).2 (by
        have := List.mem_range.mp hi'; rw [hws i (by omega), zero_add])) fun nws hnws => ?_
  have hn : ∀ i < max (κ + 1) 7, ev2 M (nws.getD i z) =
      algebraMap K E2 (LeanVM.Protocol.Whir.normVanishingAt i (kv M pc)) := fun i hi' => by
    rw [ev2_getDz hnws hz, Lvm6.QC.getD_range_map _ _ hi']
  refine hs_bind (hs2_mapB _ (fun s => algebraMap K E2 (LeanVM.Protocol.Whir.novelAt s (kv M pc))) _
      fun s hs' => hs_novG hz hone _ nws hn s (lt_of_lt_of_le (List.mem_range.mp hs') (le_max_right _ _)))
    fun novs hnovs => hs_bind (hs2_dot z _) fun d hd => hs_bind (hs2_mul _ d z) fun hv hhv =>
    hs_bind (hs_foldGTree96 hz _ rc rs hrep _ (lane4KTree96 (r.map (lw M)))
      (fun n hn' => by
        rw [Lvm6.QC.getD_range_map _ _ (by omega : n < 96), ev2_laneCN hzk]
        simp [lane4KTree96, leaf4LaneIdx, hn'])
      (fun q hq t ht => by
        rw [Lvm6.QC.getD_range_map _ _ (by omega : 64 + 8 * q + t < 96), ev2_laneCN hzk]
        have h1 : ¬ (64 + 16 * q + t < 64) := by omega
        have h2 : 64 + 16 * q + t < 128 := by omega
        have hdiv : (64 + 16 * q + t - 64) / 16 = q := by omega
        have hmod : (64 + 16 * q + t - 64) % 16 = t := by omega
        simp [lane4KTree96, leaf4LaneIdx, h1, h2, hdiv, hmod, ht])
      (fun q hq t ht => by
        have h1 : ¬ (64 + 16 * q + 8 + t < 64) := by omega
        have h2 : 64 + 16 * q + 8 + t < 128 := by omega
        have hmod : ¬ ((64 + 16 * q + 8 + t - 64) % 16 < 8) := by omega
        simp [lane4KTree96, leaf4LaneIdx, h1, h2, hmod]))
    fun fv hfv => hs_bind (hs2_add fv hv) fun o ho => hs_pure ?_
  have hL : ((List.range 7).map fun s => (hi.getD s z, novs.getD s z)).map
      (fun e => ev2 M e.1 * ev2 M e.2) = (List.range 7).map fun s =>
        (hi.map (ev2 M)).getD s 0 * algebraMap K E2 (LeanVM.Protocol.Whir.novelAt s (kv M pc)) := by
    rw [List.map_map]
    refine List.map_congr_left fun s hs' => ?_
    simp only [Function.comp_apply]
    rw [ev2_getDz (l := hi) rfl hz, ev2_getDz hnovs hz, Lvm6.QC.getD_range_map _ _ (List.mem_range.mp hs')]
  refine Prod.ext ?_ hnws
  show ev2 M o = _
  rw [ho, hfv, hhv, hz, add_zero, hd, hz, zero_add, hn κ (by omega), hx, hL,
    Lvm6.QC.eval_highF, CharTwo.sub_eq_add]

theorem hs_valAtW128N98 {c : Ctx} {M : Mem} {z one : C2} (hz : ev2 M z = 0) (hone : ev2 M one = 1)
    (k : List C2 × List C2) (κ : ℕ) (hk : ConstsOK M z (max (κ + 1) 7) k)
    {rc : List RndC} {rs : List (Lvm6.Whir.Rnd E2)} (hrep : RndsRep M rc rs)
    (hi : List C2) (pc : Cell) (r : List (Option ℕ)) :
    Hs c M (valAtW128N98 z one k κ rc hi pc r) fun o =>
      (ev2 M o.1, o.2.map (ev2 M)) =
        (foldN (algebraMap K E2 (kv M pc)) 7 rs (lane4KContig 98 (r.map (lw M))) 0 -
            (Lvm6.Whir.highF κ 7 (hi.map (ev2 M))).eval (algebraMap K E2 (kv M pc)),
         (List.range (max (κ + 1) 7)).map fun i => algebraMap K E2 (LeanVM.Protocol.Whir.normVanishingAt i (kv M pc))) := by
  have hzk := kv_re_zero hz
  have hx : ev2 M ⟨pc, z.re⟩ = algebraMap K E2 (kv M pc) := by rw [ev2_mk, hzk]; rfl
  have hx0 : ev2 M ⟨pc, z.re⟩ = algebraMap K E2 (LeanVM.Protocol.Whir.vanishingAt 0 (kv M pc)) := by
    rw [hx, vanishingAt_zero_idx]
  have hn1 : 0 + (max (κ + 1) 7 - 1) ≤ max (κ + 1) 7 := by omega
  unfold valAtW128N98
  refine hs_bind (hs_vChain hz k.1 _ (fun i hi' => (hk i hi').1) (kv M pc) _ 0 _ hn1 hx0) fun ws hws =>
    hs_bind (hs2_mapB _ (fun i => algebraMap K E2 (LeanVM.Protocol.Whir.normVanishingAt i (kv M pc))) _
      fun i hi' => hs_nStep hz i _ _ _ (hk i (List.mem_range.mp hi')).2 (by
        have := List.mem_range.mp hi'; rw [hws i (by omega), zero_add])) fun nws hnws => ?_
  have hn : ∀ i < max (κ + 1) 7, ev2 M (nws.getD i z) =
      algebraMap K E2 (LeanVM.Protocol.Whir.normVanishingAt i (kv M pc)) := fun i hi' => by
    rw [ev2_getDz hnws hz, Lvm6.QC.getD_range_map _ _ hi']
  refine hs_bind (hs2_mapB _ (fun s => algebraMap K E2 (LeanVM.Protocol.Whir.novelAt s (kv M pc))) _
      fun s hs' => hs_novG hz hone _ nws hn s (lt_of_lt_of_le (List.mem_range.mp hs') (le_max_right _ _)))
    fun novs hnovs => hs_bind (hs2_dot z _) fun d hd => hs_bind (hs2_mul _ d z) fun hv hhv =>
    hs_bind (hs_foldG98 hz _ rc rs hrep _ (lane4KContig 98 (r.map (lw M)))
      (fun n hn' => by
        rw [Lvm6.QC.getD_range_map _ _ hn', ev2_laneCN hzk]
        simp [lane4KContig, hn'])
      (fun n hn' => by simp [lane4KContig, show ¬ n < 98 by omega]))
    fun fv hfv => hs_bind (hs2_add fv hv) fun o ho => hs_pure ?_
  have hL : ((List.range 7).map fun s => (hi.getD s z, novs.getD s z)).map
      (fun e => ev2 M e.1 * ev2 M e.2) = (List.range 7).map fun s =>
        (hi.map (ev2 M)).getD s 0 * algebraMap K E2 (LeanVM.Protocol.Whir.novelAt s (kv M pc)) := by
    rw [List.map_map]
    refine List.map_congr_left fun s hs' => ?_
    simp only [Function.comp_apply]
    rw [ev2_getDz (l := hi) rfl hz, ev2_getDz hnovs hz, Lvm6.QC.getD_range_map _ _ (List.mem_range.mp hs')]
  refine Prod.ext ?_ hnws
  show ev2 M o = _
  rw [ho, hfv, hhv, hz, add_zero, hd, hz, zero_add, hn κ (by omega), hx, hL,
    Lvm6.QC.eval_highF, CharTwo.sub_eq_add]

private theorem vals4KStd_eq_foldN (laneFn : List K → ℕ → E2) (h ℓ κ : ℕ) (hh : h ≤ 64) {t : ℕ}
    (rs : List (Lvm6.Whir.Rnd E2)) (hi : List E2) (ps : Fin t → Fin (2 ^ h))
    (rows : List (List K)) (k : Fin t) :
    vals4KStd laneFn h ℓ κ hh rs hi ps rows k =
      foldN (algebraMap K E2 (K.ofBits (ps k))) ℓ rs (laneFn (rows.getD k [])) 0 -
        (Lvm6.Whir.highF κ ℓ hi).eval (algebraMap K E2 (K.ofBits (ps k))) := by
  unfold vals4KStd
  rw [foldRowE_nat _ ℓ rs (laneFn (Lvm6.Whir.rowAt rows k)) Lvm6.Whir.lane0]
  rfl

theorem valsGenW128Tree96_ok (t : ℕ) (c : Ctx) (M : Mem)
    (rc : List RndC) (rs : List (Lvm6.Whir.Rnd E2)) (hrep : RndsRep M rc rs) :
    ValsWAt (t := t) c M (vals4KStd lane4KTree96 22 7 14 (by norm_num) rs) 15
      (valsGenW128Tree96 22 14 rc) := by
  intro hi ps rows gate _
  refine hsA_of_hs (hs_bind (hs_valsPre 14 7 gate) fun e ⟨hz, hone, hk⟩ => ?_)
  refine hs_bind (hs_mapB2 _
    (fun k => (foldN (algebraMap K E2 (kv M (ps.getD k gate))) 7 rs (lane4KTree96 ((rows.getD k []).map (lw M))) 0 -
        (Lvm6.Whir.highF 14 7 (hi.map (ev2 M))).eval (algebraMap K E2 (kv M (ps.getD k gate))),
      (List.range 15).map fun i => algebraMap K E2 (LeanVM.Protocol.Whir.normVanishingAt i (kv M (ps.getD k gate)))))
    (fun o => (ev2 M o.1, o.2.map (ev2 M)))
    (fun k => hs_valAtW128Tree96 hz hone e.2.2 14 hk hrep hi _ _) _) fun prs hprs => hs_pure ⟨?_, ?_⟩
  · intro p hp
    have hcs : (prs.map Prod.fst).map (ev2 M) = (List.range ps.length).map fun k =>
        foldN (algebraMap K E2 (kv M (ps.getD k gate))) 7 rs (lane4KTree96 ((rows.getD k []).map (lw M))) 0 -
          (Lvm6.Whir.highF 14 7 (hi.map (ev2 M))).eval (algebraMap K E2 (kv M (ps.getD k gate))) := by
      have := congrArg (List.map Prod.fst) hprs
      simp only [List.map_map] at this ⊢; exact this
    have hlen : ps.length = t := by simpa [Lvm6.QC.posOf] using congrArg List.length hp
    rw [hcs]
    apply List.ext_getElem (by simp [hlen])
    intro k h1 _
    have hk' : k < t := by simpa [hlen] using h1
    have hpk : kToNat (kv M ps[k]) = (p ⟨k, hk'⟩ : ℕ) := by
      have e' := congrArg (fun l => l[k]?) hp
      simp only [Lvm6.QC.posOf, List.getElem?_map, List.getElem?_eq_getElem (by omega : k < ps.length),
        List.getElem?_ofFn, Option.map_some, hk', ↓reduceDIte] at e'
      exact Option.some.inj e'
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rw [vals4KStd_eq_foldN, ← hpk, ofBits_kToNat, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : k < ps.length), Option.getD_some]
    congr 3
    show (rows.getD k []).map (lw M) = (rows.map (·.map (lw M))).getD k []
    rw [show ([] : List K) = (([] : List (Option ℕ)).map (lw M)) from rfl, List.getD_map]
  · show (prs.map Prod.snd).map (·.map (ev2 M)) = _
    have := congrArg (List.map Prod.snd) hprs
    simp only [List.map_map] at this ⊢
    rw [← map_range_getD _ ps gate]; exact this

theorem valsGenW128N98_ok (t : ℕ) (c : Ctx) (M : Mem)
    (rc : List RndC) (rs : List (Lvm6.Whir.Rnd E2)) (hrep : RndsRep M rc rs) :
    ValsWAt (t := t) c M (vals4KStd (lane4KContig 98) 22 7 14 (by norm_num) rs) 15
      (valsGenW128N98 22 14 rc) := by
  intro hi ps rows gate _
  refine hsA_of_hs (hs_bind (hs_valsPre 14 7 gate) fun e ⟨hz, hone, hk⟩ => ?_)
  refine hs_bind (hs_mapB2 _
    (fun k => (foldN (algebraMap K E2 (kv M (ps.getD k gate))) 7 rs (lane4KContig 98 ((rows.getD k []).map (lw M))) 0 -
        (Lvm6.Whir.highF 14 7 (hi.map (ev2 M))).eval (algebraMap K E2 (kv M (ps.getD k gate))),
      (List.range 15).map fun i => algebraMap K E2 (LeanVM.Protocol.Whir.normVanishingAt i (kv M (ps.getD k gate)))))
    (fun o => (ev2 M o.1, o.2.map (ev2 M)))
    (fun k => hs_valAtW128N98 hz hone e.2.2 14 hk hrep hi _ _) _) fun prs hprs => hs_pure ⟨?_, ?_⟩
  · intro p hp
    have hcs : (prs.map Prod.fst).map (ev2 M) = (List.range ps.length).map fun k =>
        foldN (algebraMap K E2 (kv M (ps.getD k gate))) 7 rs (lane4KContig 98 ((rows.getD k []).map (lw M))) 0 -
          (Lvm6.Whir.highF 14 7 (hi.map (ev2 M))).eval (algebraMap K E2 (kv M (ps.getD k gate))) := by
      have := congrArg (List.map Prod.fst) hprs
      simp only [List.map_map] at this ⊢; exact this
    have hlen : ps.length = t := by simpa [Lvm6.QC.posOf] using congrArg List.length hp
    rw [hcs]
    apply List.ext_getElem (by simp [hlen])
    intro k h1 _
    have hk' : k < t := by simpa [hlen] using h1
    have hpk : kToNat (kv M ps[k]) = (p ⟨k, hk'⟩ : ℕ) := by
      have e' := congrArg (fun l => l[k]?) hp
      simp only [Lvm6.QC.posOf, List.getElem?_map, List.getElem?_eq_getElem (by omega : k < ps.length),
        List.getElem?_ofFn, Option.map_some, hk', ↓reduceDIte] at e'
      exact Option.some.inj e'
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rw [vals4KStd_eq_foldN, ← hpk, ofBits_kToNat, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : k < ps.length), Option.getD_some]
    congr 3
    show (rows.getD k []).map (lw M) = (rows.map (·.map (lw M))).getD k []
    rw [show ([] : List K) = (([] : List (Option ℕ)).map (lw M)) from rfl, List.getD_map]
  · show (prs.map Prod.snd).map (·.map (ev2 M)) = _
    have := congrArg (List.map Prod.snd) hprs
    simp only [List.map_map] at this ⊢
    rw [← map_range_getD _ ps gate]; exact this

theorem fpGenHorner10_5_ok : FpAt finLeaf4Std.Fv fpGenHorner10_5 := by
  intro c M sc ps gate _
  refine hsA_of_hs (hs_bind (hs_fpPre10 gate) fun e ⟨hz, hone, hk⟩ => ?_)
  refine hs_mono (hs2_mapB _ (fun k => fpV 9 5 (sc.map (ev2 M)) (kv M (ps.getD k gate))) _
    fun k _ => hs_fpAtHorner10_5 hz hone e.2.2 hk sc _) fun fs hfs p hp => ?_
  have hlen : ps.length = finLeaf4Std.Fv.t := by simpa [Lvm6.QC.posOf] using congrArg List.length hp
  rw [hfs]
  apply List.ext_getElem (by simp [hlen])
  intro k h1 _
  have hk' : k < finLeaf4Std.Fv.t := by simpa [hlen] using h1
  have hpk : kToNat (kv M ps[k]) = (p ⟨k, hk'⟩ : ℕ) := by
    have e' := congrArg (fun l => l[k]?) hp
    simp only [Lvm6.QC.posOf, List.getElem?_map, List.getElem?_eq_getElem (by omega : k < ps.length),
      List.getElem?_ofFn, Option.map_some, hk', ↓reduceDIte] at e'
    exact Option.some.inj e'
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  rw [List.getD_eq_getElem _ _ (by omega : k < ps.length)]
  show fpV 9 5 (sc.map (ev2 M)) (kv M ps[k]) =
    (Lvm6.Whir.fpolyE 9 5 (sc.map (ev2 M)) Lvm6.Whir.lane0).eval (algebraMap K E2 (K.ofBits (p ⟨k, hk'⟩)))
  rw [eval_fpolyE, ← hpk, ofBits_kToNat]

theorem fv4KStd_eq_fvE20_5 (rs : List (Lvm6.Whir.Rnd E2)) :
    fv4KStd lane4E2 20 5 (by norm_num) (t := 20) rs =
      Lvm6.Whir.fvE false 20 5 (by norm_num) (t := 20) rs := by
  funext ps rows k
  rfl

/-! ### 4.4. Multi-Group Batch Weight (`wBatchGMulti`), 2-OOD Claim & Weight Glue (`claimGlue2G`, `glueGW2`) -/

theorem hs_eqTreeScaledG {c : Ctx} {M : Mem} {z : C2} (hz : ev2 M z = 0) :
    ∀ (vs : List C2) (base : C2),
      Hs c M (eqTreeScaledG z base vs) fun out =>
        out.map (ev2 M) = (List.range (2 ^ vs.length)).map fun i =>
          ev2 M base * eqAtF (vs.map (ev2 M)) i
  | [], base => hs_pure (by simp)
  | v :: vs, base => by
    unfold eqTreeScaledG
    refine hs_bind (hs_eqTreeScaledG hz vs base) fun rest hrest => ?_
    refine hs_bind (hs_mapB2 _
      (fun a => (ev2 M a * (1 + ev2 M v), ev2 M a * ev2 M v))
      (fun p => (ev2 M p.1, ev2 M p.2))
      (fun a => hs_bind (hs2_mul a v z) fun av hav =>
        hs_bind (hs2_add a av) fun a0 ha0 => hs_pure (by
          rw [ha0, hav, hz, add_zero]; exact Prod.ext (by ring) rfl))
      rest) fun prs hprs => hs_pure ?_
    have hflat : (prs.flatMap fun p => [p.1, p.2]).map (ev2 M) =
        (rest.map (ev2 M)).flatMap fun x => [x * (1 + ev2 M v), x * ev2 M v] := by
      have h1 : ∀ (l : List (C2 × C2)) (r : List C2),
          l.map (fun p => (ev2 M p.1, ev2 M p.2)) = r.map (fun a => (ev2 M a * (1 + ev2 M v), ev2 M a * ev2 M v)) →
          (l.flatMap fun p => [p.1, p.2]).map (ev2 M) =
            (r.map (ev2 M)).flatMap fun x => [x * (1 + ev2 M v), x * ev2 M v] := by
        intro l
        induction l with
        | nil => intro r hr; cases r <;> simp at hr ⊢
        | cons p ps ih =>
          intro r hr; cases r with
          | nil => simp at hr
          | cons a as =>
            simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hr
            simp only [List.flatMap_cons, List.map_append, List.map_cons, List.map_nil,
              hr.1.1, hr.1.2, ih as hr.2]
      exact h1 prs rest hprs
    rw [hflat, hrest]
    have hsumConst : ∀ {α : Type} (L : List α), (L.map (fun _ => (2 : ℕ))).sum = L.length * 2 := by
      intro α L; induction L with
      | nil => simp
      | cons _ xs ih => simp [ih]; omega
    have hlen : (((List.range (2 ^ vs.length)).map fun i => ev2 M base * eqAtF (vs.map (ev2 M)) i).flatMap
        fun x => [x * (1 + ev2 M v), x * ev2 M v]).length = 2 ^ (v :: vs).length := by
      rw [List.length_flatMap]
      have hsum := hsumConst ((List.range (2 ^ vs.length)).map fun i => ev2 M base * eqAtF (vs.map (ev2 M)) i)
      simpa [List.length_cons, pow_succ] using hsum
    apply List.ext_getElem (by simp [hlen])
    intro k hk _
    have hk' : k < 2 ^ (v :: vs).length := by simpa [hlen] using hk
    have hq : k / 2 < 2 ^ vs.length := by rw [List.length_cons, pow_succ] at hk'; omega
    have hr2 : k % 2 < 2 := Nat.mod_lt k (by decide)
    have hidx : k = (k / 2) * 2 + k % 2 := (Nat.div_add_mod' k 2).symm
    have hget : ∀ (L : List E2) (f : E2 → List E2) (hfl : ∀ x, (f x).length = 2),
        ∀ j (hj : j < L.length) b (hb : b < 2), (L.flatMap f)[j * 2 + b]'(by
          have hl : (L.flatMap f).length = L.length * 2 := by
            rw [List.length_flatMap]
            have hmap : L.map (fun x => (f x).length) = L.map (fun _ => 2) :=
              List.map_congr_left fun x _ => hfl x
            rw [hmap, hsumConst]
          omega) = (f L[j])[b]'(by rw [hfl]; exact hb) := by
      intro L f hfl j hj b hb
      induction L generalizing j with
      | nil => simp at hj
      | cons x xs ih =>
        cases j with
        | zero =>
          simp only [List.flatMap_cons, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
          rw [List.getElem_append_left (by rw [hfl]; exact hb)]
        | succ j =>
          simp only [List.flatMap_cons, List.getElem_cons_succ]
          rw [List.getElem_append_right (by rw [hfl]; omega)]
          have hsub : (j + 1) * 2 + b - (f x).length = j * 2 + b := by rw [hfl]; omega
          simpa [hsub] using ih j (by simpa using hj)
    have hgd := hget ((List.range (2 ^ vs.length)).map fun i => ev2 M base * eqAtF (vs.map (ev2 M)) i)
      (fun x => [x * (1 + ev2 M v), x * ev2 M v]) (fun _ => rfl) (k / 2) (by simpa using hq) (k % 2) hr2
    simp only [List.getElem_map, List.getElem_range] at hgd ⊢
    have hidxEq : ∀ {α : Type} {l : List α} {i j : ℕ} (hi : i < l.length) (hj : j < l.length),
        i = j → l[i] = l[j] := fun _ _ h => by subst h; rfl
    have hgdK : (((List.range (2 ^ vs.length)).map fun i => ev2 M base * eqAtF (vs.map (ev2 M)) i).flatMap
        fun x => [x * (1 + ev2 M v), x * ev2 M v])[k] =
        ([ev2 M base * eqAtF (vs.map (ev2 M)) (k / 2) * (1 + ev2 M v),
          ev2 M base * eqAtF (vs.map (ev2 M)) (k / 2) * ev2 M v])[k % 2] :=
      (hidxEq _ _ hidx).trans hgd
    rw [hgdK]
    simp only [List.map_cons, Lvm.E2V.eqAtF]
    rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with hb0 | hb1
    · simp only [hb0, show ¬ (0 = 1) by decide, ↓reduceIte, List.getElem_cons_zero]; ring
    · simp only [hb1, ↓reduceIte, List.getElem_cons_succ, List.getElem_cons_zero]; ring

/-- Multi-claim batch gadget predicate (generalizing `ClaimAt` to fans returning `List C2`). -/
def ClaimsAt (Pre : Mem → Prop) (cs : List Lvm6.Ring.Claim)
    (G : List C2 → Cell → BM (List C2)) : Prop :=
  ∀ (c : Ctx) (M : Mem), Pre M → ∀ (x : List C2) (gate : Cell), gate.val M = 1 →
    HsA c M (G x gate) fun os => os.map (ev2 M) = cs.map fun cl => cl.1 (x.map (ev2 M))

theorem wSingle_ok {Pre : Mem → Prop} {cl : Lvm6.Ring.Claim} {G : List C2 → Cell → BM C2}
    (h : ClaimAt Pre cl G) : ClaimsAt Pre [cl] (wSingle G) :=
  fun c M hP x gate hg => hsA_bind (h c M hP x gate hg) fun v hv =>
    hsA_pure (by simp [hv])

/-- `ClaimsAt` at fixed point length `n` (used for `M = 21` where `x.length = 21`). -/
def ClaimsAtN (n : ℕ) (Pre : Mem → Prop) (cs : List Lvm6.Ring.Claim)
    (G : List C2 → Cell → BM (List C2)) : Prop :=
  ∀ (c : Ctx) (M : Mem), Pre M → ∀ (x : List C2), x.length = n → ∀ (gate : Cell), gate.val M = 1 →
    HsA c M (G x gate) fun os => os.map (ev2 M) = cs.map fun cl => cl.1 (x.map (ev2 M))

theorem wSingle_okN (n : ℕ) {Pre : Mem → Prop} {cl : Lvm6.Ring.Claim} {G : List C2 → Cell → BM C2}
    (h : ClaimAt Pre cl G) : ClaimsAtN n Pre [cl] (wSingle G) :=
  fun c M hP x _ gate hg => wSingle_ok h c M hP x gate hg

theorem eqBitsFanG_okN (n : ℕ) (Pre : Mem → Prop) (pre : List C2) (preV : List E2)
    (loLen hiVal hiLen count : ℕ) (hcnt : count ≤ 2 ^ loLen)
    (hfit : preV.length + loLen + hiLen ≤ n) (vs : ℕ → E2)
    (hpre : ∀ M, Pre M → pre.map (ev2 M) = preV) :
    ClaimsAtN n Pre
      ((List.range count).map fun m =>
        (fun pt => eqPt (preV ++ bitsF (hiVal * 2 ^ loLen + m) (loLen + hiLen)) pt, vs m))
      (eqBitsFanG pre loLen hiVal hiLen count) := by
  intro c M hP x hxlen gate _
  have hpreEq := hpre M hP
  have hpreLen : pre.length = preV.length := by rw [← hpreEq, List.length_map]
  have hloLen : ((x.drop pre.length).take loLen).length = loLen := by simp [hxlen, hpreLen]; omega
  unfold eqBitsFanG
  refine hsA_of_hs (hs_bind (hs_g2Zero _) fun z hz =>
    hs_bind (hs_g2Const 1 z) fun one hone => ?_)
  have hz2 := Lvm6.QC.ev2_of_zero hz
  have hone2 := ev2_one' hone
  refine hs_bind (hs_eqPtG hz hone2 _ _) fun ePre hePre =>
    hs_bind (hs_eqAtG hz hone2 _ _) fun eHi heHi =>
      hs_bind (hs2_mul ePre eHi z) fun base hbase =>
        hs_bind (hs_eqTreeScaledG hz2 _ base) fun tree htree => hs_pure ?_
  rw [List.map_take, htree, ← List.map_take, hloLen, List.take_range, Nat.min_eq_left hcnt, List.map_map]
  refine List.map_congr_left fun m hm => ?_
  have hm' : m < 2 ^ loLen := lt_of_lt_of_le (List.mem_range.mp hm) hcnt
  simp only [Function.comp_def]
  rw [hbase, hz2, add_zero, hePre, heHi, hpreEq, eqPt_append, eqPt_comm (bitsF _ _), eqPt_bitsF]
  simp only [List.map_take, List.map_drop, hpreLen]
  have hsplit : ((x.map (ev2 M)).drop preV.length).take (loLen + hiLen) =
      ((x.map (ev2 M)).drop preV.length).take loLen ++
        (((x.map (ev2 M)).drop (preV.length + loLen)).take hiLen) := by
    rw [List.take_add, List.drop_drop]
  rw [hsplit, eqAtF_append, show (((x.map (ev2 M)).drop preV.length).take loLen).length = loLen by
      simp [hxlen]; omega,
    eqAtF_mod _ (hiVal * 2 ^ loLen + m), show (((x.map (ev2 M)).drop preV.length).take loLen).length = loLen by
      simp [hxlen]; omega,
    show (hiVal * 2 ^ loLen + m) % 2 ^ loLen = m by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hm'],
    show (hiVal * 2 ^ loLen + m) / 2 ^ loLen = hiVal by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos loLen), Nat.div_eq_of_lt hm', Nat.zero_add]]
  ring

theorem eqBitsEvenFanG_okN (n : ℕ) (Pre : Mem → Prop) (pre : List C2) (preV : List E2)
    (loLen : ℕ) (hfit : preV.length + 1 + loLen ≤ n) (vs : ℕ → E2)
    (hpre : ∀ M, Pre M → pre.map (ev2 M) = preV) :
    ClaimsAtN n Pre
      ((List.range (2 ^ loLen)).map fun m =>
        (fun pt => eqPt (preV ++ [0] ++ bitsF m loLen) pt, vs m))
      (eqBitsEvenFanG pre loLen) := by
  intro c M hP x hxlen gate _
  have hpreEq := hpre M hP
  have hpreLen : pre.length = preV.length := by rw [← hpreEq, List.length_map]
  have hloLen : ((x.drop (pre.length + 1)).take loLen).length = loLen := by simp [hxlen, hpreLen]; omega
  unfold eqBitsEvenFanG
  refine hsA_of_hs (hs_bind (hs_g2Zero _) fun z hz =>
    hs_bind (hs_g2Const 1 z) fun one hone => ?_)
  have hz2 := Lvm6.QC.ev2_of_zero hz
  have hone2 := ev2_one' hone
  refine hs_bind (hs_eqPtG hz hone2 _ _) fun ePre hePre =>
    hs_bind (hs2_add one (x.getD pre.length z)) fun e0 he0 =>
      hs_bind (hs2_mul ePre e0 z) fun base hbase =>
        hs_mono (hs_eqTreeScaledG hz2 _ base) fun tree htree => ?_
  rw [htree, hloLen, List.map_map]
  refine List.map_congr_left fun m hm => ?_
  simp only [Function.comp_def]
  rw [hbase, hz2, add_zero, hePre, he0, hone2, Lvm6.QC.ev2_getD hz2, hpreEq, List.append_assoc,
    eqPt_append]
  simp only [List.map_take, List.map_drop, hpreLen]
  have hdrop : (x.map (ev2 M)).drop preV.length =
      (x.map (ev2 M)).getD preV.length 0 :: (x.map (ev2 M)).drop (preV.length + 1) := by
    have hlt : preV.length < (x.map (ev2 M)).length := by simp [hxlen]; omega
    rw [List.drop_eq_getElem_cons hlt, List.getD_eq_getElem _ _ hlt]
  rw [hdrop, List.singleton_append, eqPt_cons, eqPt_comm (bitsF m loLen), eqPt_bitsF]
  ring

theorem leaf4RootFan_okN (Pre : Mem → Prop) (vs : ℕ → E2) :
    ClaimsAtN 21 Pre
      ((List.range 4).map fun m =>
        (fun pt => eqPt (bitsF 0 18 ++ bitsF (4 + m) 3) pt, vs m))
      (fun x g => do
        let z' ← g2Zero ⟨g, g⟩
        let one' ← g2Const 1 z'
        let e0 ← eqAtG z' one' (x.take 18) 0
        let eTop ← g2Mul e0 (x.getD 20 z') z'
        eqTreeScaledG z' eTop ((x.drop 18).take 2)) := by
  intro c M _ x hxlen gate _
  refine hsA_of_hs (hs_bind (hs_g2Zero _) fun z hz =>
    hs_bind (hs_g2Const 1 z) fun one hone => ?_)
  have hz2 := Lvm6.QC.ev2_of_zero hz
  have hone2 := ev2_one' hone
  have hlen2 : ((x.drop 18).take 2).length = 2 := by simp [hxlen]
  refine hs_bind (hs_eqAtG hz hone2 _ _) fun e0 he0 =>
    hs_bind (hs2_mul e0 (x.getD 20 z) z) fun eTop heTop =>
      hs_mono (hs_eqTreeScaledG hz2 _ eTop) fun tree htree => ?_
  rw [htree, hlen2, List.map_map]
  refine List.map_congr_left fun m hm => ?_
  have hm4 : m < 4 := List.mem_range.mp hm
  simp only [Function.comp_def]
  rw [heTop, hz2, add_zero, he0, Lvm6.QC.ev2_getD hz2, List.map_take, List.map_take, List.map_drop,
    eqPt_append, eqPt_comm (bitsF 0 18), eqPt_bitsF, show (bitsF 0 18 : List E2).length = 18 by simp,
    eqPt_comm (bitsF (4 + m) 3), eqPt_bitsF]
  have h18 : (x.map (ev2 M)).take 18 = ((x.map (ev2 M)).take 18).take 18 := by simp
  have hd3 : ((x.map (ev2 M)).drop 18).take 3 =
      ((x.map (ev2 M)).drop 18).take 2 ++ [(x.map (ev2 M)).getD 20 0] := by
    have hlt : 20 < (x.map (ev2 M)).length := by simp [hxlen]
    rw [show (3 : ℕ) = 2 + 1 from rfl, List.take_add, List.drop_drop,
      List.drop_eq_getElem_cons hlt, List.take_succ_cons, List.take_zero, List.getD_eq_getElem _ _ hlt]
  rw [hd3, eqAtF_append, show (((x.map (ev2 M)).drop 18).take 2).length = 2 by simp [hxlen],
    eqAtF_mod _ (4 + m), show (((x.map (ev2 M)).drop 18).take 2).length = 2 by simp [hxlen],
    show (4 + m) % 2 ^ 2 = m by omega, show (4 + m) / 2 ^ 2 = 1 by omega, List.take_take, Nat.min_self]
  simp only [Lvm.E2V.eqAtF, Nat.one_mod, ↓reduceIte, show (1 : ℕ) / 2 = 0 by decide, mul_one]
  ring

theorem hsA_mapClaimsMulti {c : Ctx} {M : Mem} {n : ℕ} {Pre : Mem → Prop} (hP : Pre M)
    (x : List C2) (hx : x.length = n) {gate : Cell} (hg : gate.val M = 1) :
    ∀ {Gs : List (List C2 → Cell → BM (List C2))} {css : List (List Lvm6.Ring.Claim)},
      List.Forall₂ (fun G cs => ClaimsAtN n Pre cs G) Gs css →
      HsA c M (mapB (fun G => G x gate) Gs) fun wss =>
        wss.flatten.map (ev2 M) = css.flatten.map fun cl => cl.1 (x.map (ev2 M))
  | [], [], _ => hsA_pure rfl
  | _ :: _, _ :: _, List.Forall₂.cons h1 h2 =>
    hsA_bind (h1 c M hP x hx gate hg) fun w hw =>
      hsA_bind (hsA_mapClaimsMulti hP x hx hg h2) fun wss hwss =>
        hsA_pure (by simp only [List.flatten_cons, List.map_append, hw, hwss])

/-- **`wBatchGMulti` HAR for `M = 21` (`w₀4` with `ℓ = 7`, `κ = 14`)**:
gives `WAt Pre (w₀4 (Lvm6.Ring.batch lam css.flatten)) (wBatchGMulti Gs lc)`! -/
theorem wBatchGMulti_ok (css : List (List Lvm6.Ring.Claim)) (Gs : List (List C2 → Cell → BM (List C2)))
    (lam : E2) (lc : C2) (Pre : Mem → Prop)
    (hGs : List.Forall₂ (fun G cs => ClaimsAtN 21 Pre cs G) Gs css)
    (hlc : ∀ M, Pre M → ev2 M lc = lam)
    (hma : StackClaim6.Multiaffine 21 (Lvm6.Ring.batch lam css.flatten)) :
    WAt (ℓ := 7) Pre (w₀4 (Lvm6.Ring.batch lam css.flatten)) (wBatchGMulti Gs lc) := by
  intro c M hP rc rs hr hl τ hτ gate hgate
  have hxlen : (τ ++ rc.map (·.α)).length = 21 := by
    rw [List.length_append, List.length_map, List.Forall₂.length_eq hr, hl]
    exact by have : τ.length = 14 := hτ; omega
  unfold wBatchGMulti
  refine hsA_bind (hsA_mapClaimsMulti hP _ hxlen hgate hGs) fun wss hwss =>
    hsA_bind (hsA_of_hs (hs_g2Zero lc)) fun z hz =>
      hsA_of_hs (hs_mono (hs_hornerG hz lc wss.flatten) fun o ho => ?_)
  have hα : (rs.map (·.α)).length = 7 := by rw [List.length_map, hl]
  have hma' : Lvm6.Whir.MA ((rs.map (·.α)).length + 14)
      (w₀4 (Lvm6.Ring.batch lam css.flatten)).2 := by
    rw [hα]; exact MA_w₀4 _ hma
  rw [wFolds_snd 7 rs _ hl, foldsT_MA _ _ 14 hma']
  have hpad : Lvm6.Whir.padN 21 (rs.map (·.α) ++ τ.map (ev2 M)) = rs.map (·.α) ++ τ.map (ev2 M) := by
    have hl21 : (rs.map (·.α) ++ τ.map (ev2 M)).length = 21 := by
      rw [List.length_append, hα, List.length_map]; exact by have : τ.length = 14 := hτ; omega
    exact List.ext_getElem (by simp [Lvm6.Whir.padN, hl21]) fun i h1 h2 => by
      simp only [Lvm6.Whir.padN, List.getElem_ofFn]; rw [List.getD_eq_getElem _ _ h2]
  show ev2 M o = (Lvm6.Ring.batch lam css.flatten).1
    ((Lvm6.Whir.padN 21 (rs.map (·.α) ++ τ.map (ev2 M))).drop 7 ++
     (Lvm6.Whir.padN 21 (rs.map (·.α) ++ τ.map (ev2 M))).take 7)
  rw [hpad, List.drop_left' hα, List.take_left' hα]
  have hx : (τ ++ rc.map (·.α)).map (ev2 M) = τ.map (ev2 M) ++ rs.map (·.α) := by
    rw [List.map_append, rndsRep_alpha hr]
  have hd := dotF_powersF lam (css.flatten.map fun cl => cl.1 (τ.map (ev2 M) ++ rs.map (·.α)))
  rw [List.length_map] at hd
  show ev2 M o = dotF (powersF lam css.flatten.length)
    (css.flatten.map fun cl => cl.1 (τ.map (ev2 M) ++ rs.map (·.α)))
  rw [hd, ← hx, ← hwss, ← hlc M hP]
  show FE2.toE2 (o.val M) = _
  rw [ho, toE2_polyEvalF, List.map_map]
  rfl

/-- Representation of `TailOut2 E2 ko t (2^h)` by `TailOut2C` cells. -/
def Tail2Rep (M : Mem) {ko t n : ℕ} (oc : TailOut2C) (o : Lvm6.Whir.TailOut2 E2 ko t n) : Prop :=
  oc.hi.map (ev2 M) = o.hi ∧
  oc.z.map (ev2 M) = List.ofFn o.z ∧
  oc.z'.map (ev2 M) = List.ofFn o.z' ∧
  ev2 M oc.y = o.y ∧
  ev2 M oc.y' = o.y' ∧
  Lvm6.QC.posOf M oc.ps = List.ofFn (fun k => (o.ps k : ℕ)) ∧
  ev2 M oc.lam = o.lam ∧
  o.cSum = ∑ k : Fin t, o.lam ^ ((k : ℕ) + 3) * (oc.c.map (ev2 M)).getD k 0 ∧
  oc.c.length = t

/-- **2-OOD `claimGlue2G` HAR**: computes `gluedCSum (foldsC 7 rs σ) o.y o.y' o.lam o.cSum`. -/
theorem claimGlue2G_ok {c : Ctx} {M : Mem} (σc : C2) (rc : List RndC)
    (rs : List (Lvm6.Whir.Rnd E2)) (oc : TailOut2C)
    {ko t n : ℕ} (o : Lvm6.Whir.TailOut2 E2 ko t n)
    (hr : RndsRep M rc rs) (hoc : Tail2Rep M oc o) :
    HsA c M (claimGlue2G σc rc oc) fun s =>
      ev2 M s = Lvm6.Whir.gluedCSum (Lvm6.Whir.foldsC rs.length rs (ev2 M σc))
        o.y o.y' o.lam o.cSum := by
  obtain ⟨_, _, _, hy, hy', _, hlam, hcsum, hclen⟩ := hoc
  unfold claimGlue2G
  refine hsA_of_hs (hs_bind (hs_foldsCG rc σc) fun σf hσf =>
    hs_bind (hs_g2Zero σc) fun z hz =>
      hs_bind (hs_g2Mul oc.lam oc.y σf) fun acc1 hacc1 =>
        hs_bind (hs_g2Mul oc.lam oc.lam z) fun lam2 hlam2 =>
          hs_bind (hs_g2Mul lam2 oc.y' acc1) fun acc2 hacc2 =>
            hs_mono (hs_psumG hz oc.lam oc.c 1 lam2 acc2 (by
              rw [ev2_mul hlam2, Lvm6.QC.ev2_of_zero hz, add_zero, pow_two])) fun s hs => ?_)
  have hof : oc.c.map (ev2 M) = List.ofFn fun k : Fin t => (oc.c.map (ev2 M)).getD k 0 := by
    apply List.ext_getElem (by simp [hclen])
    intro k hk _
    simp only [List.getElem_ofFn]
    exact (List.getD_eq_getElem _ 0 hk).symm
  rw [hs, ev2_mul hacc2, ev2_mul hacc1, ev2_mul hlam2, Lvm6.QC.ev2_of_zero hz, add_zero,
    hσf rs hr, hof, psV_ofFn, hy, hy', hlam, hcsum, Lvm6.Whir.gluedCSum]
  have hsum : ∑ k : Fin t, o.lam ^ (1 + (k : ℕ) + 2) * (oc.c.map (ev2 M)).getD k 0 =
      ∑ k : Fin t, o.lam ^ ((k : ℕ) + 3) * (oc.c.map (ev2 M)).getD k 0 :=
    Finset.sum_congr rfl fun k _ => by rw [show 1 + (k : ℕ) + 2 = (k : ℕ) + 3 by omega]
  rw [hsum]; ring

/-- **2-OOD `glueGW2` HAR**: matches `wGlueE2Std_2L 9 5 13 27 22`! -/
theorem glueGW2_ok (w : Lvm6.Whir.WtE.Wt (0 + 7)) (Pre : Mem → Prop)
    (wGp : List RndC → List C2 → Cell → BM C2)
    (hwok : Lvm6.Whir.wokE 14 7 w) (hwp : WAt Pre w wGp)
    (rcP : List RndC) (rs : List (Lvm6.Whir.Rnd E2))
    (oc : TailOut2C) (o : Lvm6.Whir.TailOut2 E2 13 27 (2 ^ 22))
    (wss : List (List C2)) (hlenP : rs.length = 7) :
    WAt (ℓ := 5) (fun M => Pre M ∧ RndsRep M rcP rs ∧ Tail2Rep M oc o ∧ WsRep M oc.ps wss 15)
      (wGlueE2Std_2L 9 5 13 27 22 (Lvm6.Whir.wFolds Lvm6.Whir.WtE 7 rs w) o)
      (glueGW2 wGp rcP oc wss) := by
  intro c M ⟨hP, hrP, hoc, hws⟩ rc rs' hr' hl' τ hτ gate hgate
  obtain ⟨_, hzs, hzs', _, _, hps, hlam, _, _⟩ := hoc
  have hν : oc.z.length = 14 := by simpa using congrArg List.length hzs
  have hν' : oc.z'.length = 14 := by simpa using congrArg List.length hzs'
  have hY : (rc.map (·.α) ++ τ).map (ev2 M) = rs'.map (·.α) ++ τ.map (ev2 M) := by
    rw [List.map_append, rndsRep_alpha hr']
  have hyl : (rc.map (·.α) ++ τ).length = w.1 := by
    have hτ' : τ.length = 9 := hτ
    rw [List.length_append, List.length_map, List.Forall₂.length_eq hr', hl', hτ', hwok.1]
  unfold glueGW2
  refine hsA_bind (hwp c M hP rcP rs hrP hlenP _ hyl gate hgate) fun pv hpv => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Zero oc.lam)) fun z hz => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Const 1 z)) fun one hone => ?_
  have hone' : ev2 M one = 1 := ev2_one' hone
  refine hsA_bind (hsA_prodFG hz hone' oc.z.length (eqFac z one oc.z)
    (fun i X => 1 + ((oc.z.map (ev2 M)).getD i 0 + X))
    (fun i x => hsA_of_hs (hs_eqFac hz hone' oc.z i x)) _) fun ev hev => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul oc.lam ev pv)) fun acc1 hacc1 => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul oc.lam oc.lam z)) fun lam2 hlam2 => ?_
  refine hsA_bind (hsA_prodFG hz hone' oc.z'.length (eqFac z one oc.z')
    (fun i X => 1 + ((oc.z'.map (ev2 M)).getD i 0 + X))
    (fun i x => hsA_of_hs (hs_eqFac hz hone' oc.z' i x)) _) fun ev' hev' => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul lam2 ev' acc1)) fun acc2 hacc2 => ?_
  refine hsA_mono (hsA_colsGW hz hone' oc.lam _ (by omega : oc.z.length ≤ 15) oc.ps wss 1 lam2 acc2 hws (by
    rw [ev2_mul hlam2, Lvm6.QC.ev2_of_zero hz, add_zero, pow_two])) fun r hr => ?_
  have hma : Lvm6.Whir.MA ((rs'.map (·.α)).length + 9)
      (wGlueE2Std_2L 9 5 13 27 22 (Lvm6.Whir.wFolds Lvm6.Whir.WtE 7 rs w) o).2 := by
    rw [List.length_map, hl']
    exact (hglue_E2Std_2L (by norm_num) w hwok rs o).2
  rw [wFolds_snd 5 rs' _ hl', foldsT_MA _ _ 9 hma, hr, ev2_mul hacc2, ev2_mul hacc1, ev2_mul hlam2,
    Lvm6.QC.ev2_of_zero hz, add_zero, hev, hev', hpv, ← hY]
  have hps' : oc.ps.map (fun x => kToNat (kv M x)) = List.ofFn fun k => (o.ps k : ℕ) := hps
  rw [hps', colsV_ofFn, hν, hν', ← eqL_eq o.z _ hzs, ← eqL_eq o.z' _ hzs', hlam]
  have hsum : ∑ k : Fin 27, o.lam ^ (1 + (k : ℕ) + 2) *
        Lvm6.Whir.colL 14 (o.ps k) ((rc.map (·.α) ++ τ).map (ev2 M)) =
      ∑ k : Fin 27, o.lam ^ ((k : ℕ) + 3) *
        Lvm6.Whir.colL 14 (o.ps k) ((rc.map (·.α) ++ τ).map (ev2 M)) :=
    Finset.sum_congr rfl fun k _ => by rw [show 1 + (k : ℕ) + 2 = (k : ℕ) + 3 by omega]
  rw [hsum]
  show _ = _ + o.lam * _ + o.lam ^ 2 * _ + _
  ring

/-! ### 4.5. Position Equality (`posL6_eq_posE2`) & 2-Level 4-ary Opening `afterV` Replay -/

/-- The 4-ary driver's extracted positions `posL6` match WHIR's `posE2` on the same `.pos` draw cells! -/
theorem posL6_eq_posE2 {P : List PE6} {os : List Open4Q} {ws : List Word} {M : Mem}
    (hplan : plan4OkB P os = true) (hsz : hashedLen6 P ≤ 8 * ws.length)
    (hM : ∀ j < ws.length, M.k j = laneK ws j)
    {h c kq t pd0 aPos : ℕ}
    (hc : 0 < c) (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c)
    (hpd : pd0 + (kq + 1) ≤ P.length)
    (hans : ∀ j < kq + 1, ev2 M (ansAt aPos j) =
      e2OfE (Lvm.FS.chalOf (Lvm.Replay.aOf (decode6 P ws) (pd0 + j)))) :
    (List.range t).map (fun j => posL6 P ws (pd0 + j / c) (j % c * h) h) =
      List.ofFn fun k : Fin t =>
        (Lvm6.Whir.posE2 h c (kq + 1) t hc ht (fun j => ev2 M (ansAt aPos j)) k : ℕ) := by
  apply List.ext_getElem (by simp)
  intro k hk _
  have hkt : k < t := by simpa using hk
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  have hdiv : k / c < kq + 1 := Nat.div_lt_of_lt_mul (lt_of_lt_of_le hkt (by rw [Nat.mul_comm]; exact ht))
  have hmodc : k % c < c := Nat.mod_lt k hc
  have hsh : k % c * h + h ≤ 128 := by
    have h1 : (k % c + 1) * h ≤ c * h := Nat.mul_le_mul_right h hmodc
    rw [Nat.add_mul, one_mul] at h1
    omega
  have he2 : Lvm6.Whir.e2Nat (ev2 M (ansAt aPos (k / c))) =
      Lvm6.Q.drawN (Lvm.Replay.aOf (decode6 P ws) (pd0 + k / c)) := by
    rw [hans (k / c) hdiv]
    have h1 := answerBits_mod_128 (Lvm.Replay.aOf (decode6 P ws) (pd0 + k / c))
    rw [Lvm.VEq.answerBits_eq] at h1
    rw [← h1]
    simp only [Lvm6.Whir.e2Nat, e2OfE, LeanVM.Protocol.Verifier.eToNat]
    have b0 := ((Lvm.FS.chalOf (Lvm.Replay.aOf (decode6 P ws) (pd0 + k / c))).limb 0).toBitVec.isLt
    have b1 := ((Lvm.FS.chalOf (Lvm.Replay.aOf (decode6 P ws) (pd0 + k / c))).limb 1).toBitVec.isLt
    simp only [LeanVM.Protocol.Verifier.kToNat] at *
    omega
  unfold Lvm6.Whir.posE2
  dsimp only
  rw [he2, ← Nat.pow_mul, Nat.mul_comm h (k % c), ← Nat.shiftRight_eq_div_pow]
  exact Lvm6.Q.posL6_eq P ws _ (pd0 + k / c) (k % c * h) h fun n hn1 hn2 =>
    (testBit_drawN4 hplan hsz (by omega) (by omega)).symm

private theorem qPos_midLeaf4Std (qv : List E2) (k : Fin 27) :
    (Lvm6.Whir.qPos midLeaf4Std.L qv k : ℕ) =
      (Lvm6.Whir.posE2 22 5 6 27 (by decide) (by decide) (fun j => qv.getD j 0) k : ℕ) := rfl

private theorem fPos_finLeaf4Std (qv : List E2) (k : Fin 20) :
    (Lvm6.Whir.fPos finLeaf4Std.Fv qv k : ℕ) =
      (Lvm6.Whir.posE2 20 6 4 20 (by decide) (by decide) (fun j => qv.getD j 0) k : ℕ) := rfl

private theorem hsA_of_ok {α : Type} {c : Ctx} {M : Mem} {m : BM α} {p : Ptr} {P : α → Prop}
    (h : HsA c M m P) (hok : Ok c M m p) : P (m p).1 := h p hok.1 hok.2

/-- Named `BM Unit` body of the 2-level 4-ary WHIR opening check (`levelGenW4_2` + `claimGlue2G` + `finGen4`). -/
def open4Prog (isPure : Bool) (B : ℕ) (gate : Cell) (σc : C2)
    (w0 : List RndC → List C2 → Cell → BM C2)
    (a0Rnd a0Hi a0Ood a0Y a0Pos a0Lam a1Rnd a1Sc a1Pos a1Sum : ℕ)
    (o0 o1 : Open4Q) (e0 e1 : ℕ) : BM Unit := do
  let (r0, c0, p0) ← levelGenW4_2 7 13 o0.t
    (posGen (bOf4 B 0) 22 5 5 o0.t)
    (if isPure then valsGenW128N98 22 14 else valsGenW128Tree96 22 14)
    a0Rnd a0Hi a0Ood a0Y a0Pos a0Lam o0 e0 (if isPure then 98 else 96) gate
  let s1 ← claimGlue2G σc r0 c0
  let w1 := glueGW2 w0 r0 c0 p0
  let _ ← finGen4 517 9 5 (posGen (bOf4 B 1) 20 6 3 o1.t)
    (fvGen 20 5 9) fpGenHorner10_5 w1
    a1Rnd a1Sc a1Pos a1Sum o1 e1 64 s1 gate
  pure ()

/-- **Unified 2-level 4-ary WHIR opening `afterV` theorem**:
given the circuit assertions for `levelGenW4_2` (L0) + `claimGlue2G` + `finGen4` (L1) and the
transcript segments produced by `sim_walk4_plain` + `sim_stepItem4` along `openPart2`,
proves `afterV (lad4PStd mid fin (w₀4 cl) cl.2) vo = some (.ret true)`! -/
theorem open4_afterV_of_cc {c : Ctx} {M : Mem} {P : List PE6} {os : List Open4Q} {ws : List Word}
    (hplan : plan4OkB P os = true) (hsz : hashedLen6 P ≤ 8 * ws.length)
    (hM : ∀ j < ws.length, M.k j = laneK ws j)
    (isPure : Bool) (B : ℕ) (gate : Cell) (hg : gate.val M = 1)
    (a0Rnd a0Hi a0B a0Ood a0Y a0Pos a0Lam a1Rnd a1Sc a1B a1Pos a1Sum : ℕ)
    (o0 o1 : Open4Q) (ho0t : o0.t = 27) (ho0h : o0.h = 22) (ho0per : o0.per = 5) (ho0row : o0.row = if isPure then 784 else 768)
    (ho0pd : o0.pd0 + 6 ≤ P.length)
    (ho1t : o1.t = 20) (ho1h : o1.h = 20) (ho1per : o1.per = 6) (ho1row : o1.row = 512)
    (ho1pd : o1.pd0 + 4 ≤ P.length)
    (cl : StackClaim6) (hclMA : cl.Multiaffine 21) (σc : C2) (hσ : ev2 M σc = cl.2)
    (w0 : List RndC → List C2 → Cell → BM C2) (Pre : Mem → Prop) (hPre : Pre M)
    (hw0 : WAt (ℓ := 7) Pre (w₀4 cl) w0)
    -- Circuit satisfaction (`Ok`) for L0, claimGlue2G, and L1:
    (pL0 : Ptr)
    (hOk : Ok c M (open4Prog isPure B gate σc w0 a0Rnd a0Hi a0Ood a0Y a0Pos a0Lam a1Rnd a1Sc a1Pos a1Sum
      o0 o1 (eLane6 P o0.i0) (eLane6 P o1.i0)) pL0)
    -- Transcript segments matching `openPart2` (plain + `.cap4 1` + `.pos 0` + `.open4 0` + `.pos 1` + `.open4 1`):
    {v0Rnd v0HiB v0OodY v0Pos v0Lam v1Rnd v1ScB v1Pos v1Sum : List V.Val}
    (hp0Rnd : PowLay M (layItems (Lvm6.rep 7 [.E 4, .G 16, .D 1]) a0Rnd))
    (hn0Rnd : NoRows v0Rnd) (he0Rnd : EvMatch M (layItems (Lvm6.rep 7 [.E 4, .G 16, .D 1]) a0Rnd) (v0Rnd.map toEv))
    (hp0HiB : PowLay M (layItems [.E 7, .B] a0Hi))
    (hn0HiB : NoRows v0HiB) (he0HiB : EvMatch M (layItems [.E 7, .B] a0Hi) (v0HiB.map toEv))
    (ha0B : a0B = a0Hi + 14)
    (hp0OodY : PowLay M (layItems [.D 28, .E 2] a0Ood))
    (hn0OodY : NoRows v0OodY) (he0OodY : EvMatch M (layItems [.D 28, .E 2] a0Ood) (v0OodY.map toEv))
    (ha0Y : a0Y = a0Ood + 9 * 28)
    (hp0Pos : PowLay M (layItems [.G 21, .D 5] a0Pos))
    (hn0Pos : NoRows v0Pos) (he0Pos : EvMatch M (layItems [.G 21, .D 5] a0Pos) (v0Pos.map toEv))
    (hans0 : ∀ j < 6, ev2 M (ansAt a0Pos j) = e2OfE (Lvm.FS.chalOf (Lvm.Replay.aOf (decode6 P ws) (o0.pd0 + j))))
    (hp0Lam : PowLay M (layItems [.G 16] a0Lam))
    (hn0Lam : NoRows v0Lam) (he0Lam : EvMatch M (layItems [.G 16] a0Lam) (v0Lam.map toEv))
    (hp1Rnd : PowLay M (layItems (Lvm6.rep 5 [.E 4, .G 16, .D 1]) a1Rnd))
    (hn1Rnd : NoRows v1Rnd) (he1Rnd : EvMatch M (layItems (Lvm6.rep 5 [.E 4, .G 16, .D 1]) a1Rnd) (v1Rnd.map toEv))
    (hp1ScB : PowLay M (layItems [.E 517, .B] a1Sc))
    (hn1ScB : NoRows v1ScB) (he1ScB : EvMatch M (layItems [.E 517, .B] a1Sc) (v1ScB.map toEv))
    (ha1B : a1B = a1Sc + 2 * 517)
    (hp1Pos : PowLay M (layItems [.G 20, .D 3] a1Pos))
    (hn1Pos : NoRows v1Pos) (he1Pos : EvMatch M (layItems [.G 20, .D 3] a1Pos) (v1Pos.map toEv))
    (hans1 : ∀ j < 4, ev2 M (ansAt a1Pos j) = e2OfE (Lvm.FS.chalOf (Lvm.Replay.aOf (decode6 P ws) (o1.pd0 + j))))
    (hp1Sum : PowLay M (layItems (Lvm6.rep 9 (Lvm6.rnd 2 2)) a1Sum))
    (hn1Sum : NoRows v1Sum) (he1Sum : EvMatch M (layItems (Lvm6.rep 9 (Lvm6.rnd 2 2)) a1Sum) (v1Sum.map toEv)) :
    let v0Open := [V.Val.rows 0 ((List.range o0.t).map fun j => posL6 P ws (o0.pd0 + j / o0.per) (j % o0.per * o0.h) o0.h)
      (rowsOf M (canonOpenRows4 o0 (o0.row / 8) (eLane6 P o0.i0 + 1)))]
    let v1Open := [V.Val.rows 1 ((List.range o1.t).map fun j => posL6 P ws (o1.pd0 + j / o1.per) (j % o1.per * o1.h) o1.h)
      (rowsOf M (canonOpenRows4 o1 (o1.row / 8) (eLane6 P o1.i0 + 1)))]
    afterV (lad4PStd (if isPure then midPure4Std else midLeaf4Std) finLeaf4Std (w₀4 cl) cl.2)
      (v0Rnd ++ v0HiB ++ [.cap 20 64] ++ v0OodY ++ v0Pos ++ v0Lam ++ v0Open ++
       v1Rnd ++ v1ScB ++ v1Pos ++ v1Open ++ v1Sum) = some (.ret true) := by
  -- 1. Extract all round/draw/scalar/query values from the transcript segments via `afterV`
  have hRndLay : ∀ ℓ a, bl (layItems (Lvm6.rep ℓ [.E 4, .G 16, .D 1]) a) = layRounds 16 ℓ a := by
    intro ℓ
    induction ℓ with
    | zero => intro a; rfl
    | succ ℓ ih =>
      intro a
      rw [rep_succ, layItems_append, bl_append]
      have h1 : layEnd [.E 4, .G 16, .D 1] a = a + 27 := by simp [layEnd]
      rw [h1, ih (a + 27)]
      simp [layRounds, layRound, layItems, bl, List.range_succ]
  -- L0 rounds
  have hR0 : RunsO M (bl (layItems (Lvm6.rep 7 [.E 4, .G 16, .D 1]) a0Rnd))
      (Lvm6.Whir.roundsP Lvm6.Whir.chalE2 16 7) (RndsRep M (roundsCells 7 a0Rnd)) := by
    rw [hRndLay]; exact runsO_roundsP M (by decide) 7 a0Rnd
  obtain ⟨rs0, hrs0V, hrs0Rep⟩ := afterV_of_runsO_bl hR0 hp0Rnd hn0Rnd he0Rnd
  have hrs0Len : rs0.length = 7 := by rw [← hrs0Rep.length_eq]; simp [roundsCells]
  -- L0 hi + sep
  have hHiBLay : bl (layItems [.E 7, .B] a0Hi) = bl (layItems [.E 7] a0Hi) ++ [.b (.d a0B 0)] := by
    rw [ha0B]; simp [layItems, bl]
  have hHiB : RunsO M (bl (layItems [.E 7, .B] a0Hi))
      (Lvm6.Whir.readFs Lvm6.Whir.chalE2 7 >>= fun hi => Lvm6.Whir.chalE2T.sep >>= fun _ => pure hi)
      (· = ((List.range 7).map fun j => ld2 (a0Hi + 2 * j)).map (ev2 M)) := by
    rw [hHiBLay]
    refine runsO_bind (runsO_readFs M 7 a0Hi) fun hi hhi =>
      runsO_bind (runsO_sep M a0B) fun _ _ => runsO_pure (by rw [hhi, List.map_map]; rfl)
  obtain ⟨hi0, hhi0V, hhi0Eq⟩ := afterV_of_runsO_bl hHiB hp0HiB hn0HiB he0HiB
  -- L0 OOD 28 draws + 2 E2 evals
  have hOodLay : layItems [.D 28, .E 2] a0Ood =
      layItems [.D 28] a0Ood ++ (layItems [.E 1] a0Y ++ (layItems [.E 1] (a0Y + 2) ++ [])) := by
    rw [ha0Y]
    simp only [layItems, List.append_nil, List.range_succ, List.range_zero,
      List.nil_append, List.map_singleton, List.cons_append]
    rfl
  have hOodR : Runs M (layItems [.D 28, .E 2] a0Ood)
      (draws4E2 27 >>= fun zv => e2Read >>= fun y => e2Read >>= fun y' => pure (zv, y, y'))
      (· = (draws M a0Ood 28, ev2 M (ld2 a0Y), ev2 M (ld2 (a0Y + 2)))) := by
    rw [hOodLay]
    refine runs_bind (runs_draws4E2 M 27 a0Ood) fun zv hzv =>
      runs_bind (runs_e2Read' M a0Y) fun y hy =>
        runs_bind (runs_e2Read' M (a0Y + 2)) fun y' hy' => runs_pure (by rw [hzv, hy, hy'])
  obtain ⟨⟨zv0, y0, y0'⟩, hOodV, hOodEq⟩ := afterV_of_runs hOodR hp0OodY hn0OodY he0OodY
  have hzv0Eq : zv0 = draws M a0Ood 28 := congrArg Prod.fst hOodEq
  have hy0Eq : y0 = ev2 M (ld2 a0Y) := congrArg (fun p => p.2.1) hOodEq
  have hy0'Eq : y0' = ev2 M (ld2 (a0Y + 2)) := congrArg (fun p => p.2.2) hOodEq
  -- L0 pos group (`G 21, D 5`)
  have hPos0R : RunsO M (bl (layItems [.G 21, .D 5] a0Pos)) (Lvm6.Whir.chalE2.grp 21 5)
      (fun qv => qv = ev2 M (ld2 (a0Pos + 1)) :: draws M (a0Pos + 10) 5) :=
    runsO_ground M (by decide) 5 a0Pos
  obtain ⟨qv0, hqv0V, hqv0Eq⟩ := afterV_of_runsO_bl hPos0R hp0Pos hn0Pos he0Pos
  -- L0 lam group (`G 16, D 0`)
  have hLam0Lay : bl (layItems [.G 16] a0Lam) = bl (layItems [.G 16, .D 0] a0Lam) := by
    simp [layItems, layEnd, bl]
  have hLam0R : RunsO M (bl (layItems [.G 16] a0Lam)) (Lvm6.Whir.chalE2.grp 16 0)
      (fun lv => lv = [ev2 M (ld2 (a0Lam + 1))]) := by
    rw [hLam0Lay]; simpa [draws] using runsO_ground M (by decide) 0 a0Lam
  obtain ⟨lv0, hlv0V, hlv0Eq⟩ := afterV_of_runsO_bl hLam0R hp0Lam hn0Lam he0Lam
  -- L1 rounds
  have hR1 : RunsO M (bl (layItems (Lvm6.rep 5 [.E 4, .G 16, .D 1]) a1Rnd))
      (Lvm6.Whir.roundsP Lvm6.Whir.chalE2 16 5) (RndsRep M (roundsCells 5 a1Rnd)) := by
    rw [hRndLay]; exact runsO_roundsP M (by decide) 5 a1Rnd
  obtain ⟨rs1, hrs1V, hrs1Rep⟩ := afterV_of_runsO_bl hR1 hp1Rnd hn1Rnd he1Rnd
  have hrs1Len : rs1.length = 5 := by rw [← hrs1Rep.length_eq]; simp [roundsCells]
  -- L1 sc + sep
  have hScBLay : bl (layItems [.E 517, .B] a1Sc) = bl (layItems [.E 517] a1Sc) ++ [.b (.d a1B 0)] := by
    rw [ha1B]; simp [layItems, layEnd, bl]
  have hScB : RunsO M (bl (layItems [.E 517, .B] a1Sc))
      (Lvm6.Whir.readFs Lvm6.Whir.chalE2 517 >>= fun s => Lvm6.Whir.chalE2T.sep >>= fun _ => pure s)
      (· = ((List.range 517).map fun j => ld2 (a1Sc + 2 * j)).map (ev2 M)) := by
    rw [hScBLay]
    refine runsO_bind (runsO_readFs M 517 a1Sc) fun s hs =>
      runsO_bind (runsO_sep M a1B) fun _ _ => runsO_pure (by rw [hs, List.map_map]; rfl)
  obtain ⟨sc1, hsc1V, hsc1Eq⟩ := afterV_of_runsO_bl hScB hp1ScB hn1ScB he1ScB
  -- L1 pos group (`G 20, D 3`)
  have hPos1R : RunsO M (bl (layItems [.G 20, .D 3] a1Pos)) (Lvm6.Whir.chalE2.grp 20 3)
      (fun qv => qv = ev2 M (ld2 (a1Pos + 1)) :: draws M (a1Pos + 10) 3) :=
    runsO_ground M (by decide) 3 a1Pos
  obtain ⟨qv1, hqv1V, hqv1Eq⟩ := afterV_of_runsO_bl hPos1R hp1Pos hn1Pos he1Pos
  -- 2. Construct the exact L0 `TailOut2` and check circuit satisfaction via `HsA`
  have hPos0Map : (fun j : Fin 6 => ev2 M (ansAt a0Pos j)) = (fun j : Fin 6 => qv0.getD j 0) := by
    funext j; exact (ground_ans hqv0Eq (j := j) (by omega)).symm
  have hPos1Map : (fun j : Fin 4 => ev2 M (ansAt a1Pos j)) = (fun j : Fin 4 => qv1.getD j 0) := by
    funext j; exact (ground_ans hqv1Eq (j := j) (by omega)).symm
  have hps0Eq : (List.range o0.t).map (fun j => posL6 P ws (o0.pd0 + j / o0.per) (j % o0.per * o0.h) o0.h) =
      List.ofFn fun k => (Lvm6.Whir.qPos midLeaf4Std.L qv0 k : ℕ) := by
    rw [ho0t, ho0h, ho0per]
    have h1 := posL6_eq_posE2 hplan hsz hM (h := 22) (c := 5) (kq := 5) (t := 27) (pd0 := o0.pd0) (aPos := a0Pos)
      (by decide) (by decide) (by decide) ho0pd hans0
    rw [h1]
    exact congrArg List.ofFn (funext fun k => by rw [qPos_midLeaf4Std, hPos0Map])
  have hps1Eq : (List.range o1.t).map (fun j => posL6 P ws (o1.pd0 + j / o1.per) (j % o1.per * o1.h) o1.h) =
      List.ofFn fun k => (Lvm6.Whir.fPos finLeaf4Std.Fv qv1 k : ℕ) := by
    rw [ho1t, ho1h, ho1per]
    have h1 := posL6_eq_posE2 hplan hsz hM (h := 20) (c := 6) (kq := 3) (t := 20) (pd0 := o1.pd0) (aPos := a1Pos)
      (by decide) (by decide) (by decide) ho1pd hans1
    rw [h1]
    exact congrArg List.ofFn (funext fun k => by rw [fPos_finLeaf4Std, hPos1Map])
  set rows0 := rowsOf M (canonOpenRows4 o0 (if isPure then 98 else 96) (eLane6 P o0.i0 + 1))
  set rows1 := rowsOf M (canonOpenRows4 o1 64 (eLane6 P o1.i0 + 1))
  have hwd0 : o0.row / 8 = if isPure then 98 else 96 := by rw [ho0row]; cases isPure <;> decide
  have hwd1 : o1.row / 8 = 64 := by rw [ho1row]
  set lam0 : E2 := lv0.getD 0 0
  have hlam0Eq : lam0 = ev2 M (ansAt a0Lam 0) := by rw [show lam0 = lv0.getD 0 0 from rfl, hlv0Eq]; rfl
  set valsFn0 := vals4KStd (if isPure then lane4KContig 98 else lane4KTree96) 22 7 14 (by norm_num) rs0
  set o0Out : Lvm6.Whir.TailOut2 E2 13 27 (2 ^ 22) :=
    ⟨hi0, (Lvm6.Whir.ood2Split midLeaf4Std.L (Lvm6.Whir.gv zv0)).1,
      (Lvm6.Whir.ood2Split midLeaf4Std.L (Lvm6.Whir.gv zv0)).2, y0, y0',
      Lvm6.Whir.qPos midLeaf4Std.L qv0, lam0,
      ∑ k : Fin 27, lam0 ^ ((k : ℕ) + 3) * valsFn0 hi0 (Lvm6.Whir.qPos midLeaf4Std.L qv0) rows0 k⟩
  -- Run the `HsA` chain through `hOk`!
  have hMain :
      HsA c M
        (open4Prog isPure B gate σc w0 a0Rnd a0Hi a0Ood a0Y a0Pos a0Lam a1Rnd a1Sc a1Pos a1Sum
          o0 o1 (eLane6 P o0.i0) (eLane6 P o1.i0))
        (fun _ =>
          (∀ k : Fin 20, finLeaf4Std.fv rs1 (Lvm6.Whir.fPos finLeaf4Std.Fv qv1) rows1 k =
            (finLeaf4Std.Fv.fpoly sc1 Lvm6.Whir.lane0).eval
              (finLeaf4Std.Fv.dom (Lvm6.Whir.fPos finLeaf4Std.Fv qv1 k))) ∧
          afterV (finLeaf4Std.chk
            (Lvm6.Whir.wFolds Lvm6.Whir.WtE 5 rs1
              (wGlueE2Std_2L 9 5 13 27 22 (Lvm6.Whir.wFolds Lvm6.Whir.WtE 7 rs0 (w₀4 cl)) o0Out))
            (Lvm6.Whir.foldsC 5 rs1
              (Lvm6.Whir.gluedCSum (Lvm6.Whir.foldsC 7 rs0 cl.2)
                o0Out.y o0Out.y' o0Out.lam o0Out.cSum))
            sc1) v1Sum = some (.ret true)) := by
    unfold open4Prog
    have hL0Har :
        HsA c M
          (levelGenW4_2 7 13 o0.t (posGen (bOf4 B 0) 22 5 5 o0.t)
            (if isPure then valsGenW128N98 22 14 else valsGenW128Tree96 22 14)
            a0Rnd a0Hi a0Ood a0Y a0Pos a0Lam o0 (eLane6 P o0.i0) (if isPure then 98 else 96) gate)
          (fun res => res.1 = roundsCells 7 a0Rnd ∧ Tail2Rep M res.2.1 o0Out ∧ WsRep M res.2.1.ps res.2.2 15) := by
      unfold levelGenW4_2
      rw [roundsGen_eq]
      refine hsA_bind (hsA_pure (P := fun rc => rc = roundsCells 7 a0Rnd) rfl) fun rc hrc => ?_
      subst hrc
      have hpos0 : HsA c M (posGen (bOf4 B 0) 22 5 5 o0.t (fun j => ansAt a0Pos j) gate)
          (fun ps => Lvm6.QC.posOf M ps = List.ofFn fun k : Fin 27 => (Lvm6.Whir.qPos midLeaf4Std.L qv0 k : ℕ)) := by
        rw [ho0t]
        refine hsA_mono (posE2Har (bOf4 B 0) 22 5 5 27 (by decide) (by decide) (by decide) (by decide)
            c M (fun j => ansAt a0Pos j) gate hg) fun ps hps => ?_
        rw [hps]
        exact congrArg List.ofFn (funext fun k => by rw [qPos_midLeaf4Std, hPos0Map])
      refine hsA_bind hpos0 fun ps hps => ?_
      have hvals0 : HsA c M ((if isPure then valsGenW128N98 22 14 else valsGenW128Tree96 22 14)
            (roundsCells 7 a0Rnd) ((List.range 7).map fun j => ld2 (a0Hi + 2 * j)) ps
            (canonOpenRows4 o0 (if isPure then 98 else 96) (eLane6 P o0.i0 + 1)) gate)
          (fun r => r.1.map (ev2 M) = List.ofFn (valsFn0 hi0 (Lvm6.Whir.qPos midLeaf4Std.L qv0) rows0) ∧
            WsRep M ps r.2 15) := by
        cases isPure with
        | false =>
          refine hsA_mono (valsGenW128Tree96_ok 27 c M _ rs0 hrs0Rep _ ps _ gate hg) fun r ⟨hr1, hr2⟩ =>
            ⟨by rw [hr1 _ hps, ← hhi0Eq]; rfl, hr2⟩
        | true =>
          refine hsA_mono (valsGenW128N98_ok 27 c M _ rs0 hrs0Rep _ ps _ gate hg) fun r ⟨hr1, hr2⟩ =>
            ⟨by rw [hr1 _ hps, ← hhi0Eq]; rfl, hr2⟩
      refine hsA_bind hvals0 fun r ⟨hr1, hr2⟩ => hsA_pure ⟨rfl, ?_, hr2⟩
      have hz1 : ((List.range 14).map fun j => ld2 (a0Ood + 9 * j)).map (ev2 M) = List.ofFn o0Out.z := by
        apply List.ext_getElem (by simp)
        intro j hj1 hj2
        have hj14 : j < 14 := by simpa using hj1
        rw [List.getElem_ofFn]
        simp only [List.getElem_map, List.getElem_range, o0Out, Lvm6.Whir.ood2Split, Lvm6.Whir.gv,
          Fin.appendEquiv, Equiv.coe_fn_symm_mk, Fin.val_castAdd, hzv0Eq, draws,
          List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega : j < 28),
          Option.map_some, Option.getD_some]
      have hz2 : ((List.range 14).map fun j => ld2 (a0Ood + 9 * (14 + j))).map (ev2 M) = List.ofFn o0Out.z' := by
        apply List.ext_getElem (by simp)
        intro j hj1 hj2
        have hj14 : j < 14 := by simpa using hj1
        rw [List.getElem_ofFn]
        simp only [List.getElem_map, List.getElem_range, o0Out, Lvm6.Whir.ood2Split, Lvm6.Whir.gv,
          Fin.appendEquiv, Equiv.coe_fn_symm_mk, Fin.val_natAdd, hzv0Eq, draws,
          List.getD_eq_getElem?_getD, List.getElem?_map, show midLeaf4Std.L.ko + 1 = 14 from rfl,
          List.getElem?_range (by omega : 14 + j < 28), Option.map_some, Option.getD_some]
      refine ⟨hhi0Eq.symm, hz1, hz2, hy0Eq.symm, hy0'Eq.symm, hps, hlam0Eq.symm, ?_, ?_⟩
      · show ∑ k : Fin 27, o0Out.lam ^ ((k : ℕ) + 3) * valsFn0 hi0 (Lvm6.Whir.qPos midLeaf4Std.L qv0) rows0 k = _
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hr1, List.getD_eq_getElem _ _ (by simp [show midLeaf4Std.L.t = 27 from rfl]), List.getElem_ofFn]
        rfl
      · have := congrArg List.length hr1
        simpa [show midLeaf4Std.L.t = 27 from rfl] using this
    refine hsA_bind hL0Har fun ⟨r0, c0, p0⟩ ⟨hr0Eq, hc0Rep, hp0Ws⟩ => ?_
    subst hr0Eq
    refine hsA_bind (claimGlue2G_ok σc _ rs0 c0 o0Out hrs0Rep hc0Rep) fun s1 hs1 => ?_
    rw [hrs0Len, hσ] at hs1
    set w1 := glueGW2 w0 (roundsCells 7 a0Rnd) c0 p0
    have hw1 : WAt (ℓ := 5) (fun M' => Pre M' ∧ RndsRep M' (roundsCells 7 a0Rnd) rs0 ∧
        Tail2Rep M' c0 o0Out ∧ WsRep M' c0.ps p0 15)
        (wGlueE2Std_2L 9 5 13 27 22 (Lvm6.Whir.wFolds Lvm6.Whir.WtE 7 rs0 (w₀4 cl)) o0Out) w1 :=
      glueGW2_ok (w₀4 cl) Pre w0 ⟨rfl, MA_w₀4 cl hclMA⟩ hw0 _ rs0 c0 o0Out p0 hrs0Len
    -- Now run `finGen4`!
    refine hsA_bind (P := fun _ => _) ?_ fun _ hfin => hsA_pure hfin
    unfold finGen4
    have hpos1 : HsA c M (posGen (bOf4 B 1) 20 6 3 o1.t (fun j => ansAt a1Pos j) gate)
        (fun ps => Lvm6.QC.posOf M ps = List.ofFn fun k : Fin 20 => (Lvm6.Whir.fPos finLeaf4Std.Fv qv1 k : ℕ)) := by
      rw [ho1t]
      refine hsA_mono (posE2Har (bOf4 B 1) 20 6 3 20 (by decide) (by decide) (by decide) (by decide)
          c M (fun j => ansAt a1Pos j) gate hg) fun ps hps => ?_
      rw [hps]
      exact congrArg List.ofFn (funext fun k => by rw [fPos_finLeaf4Std, hPos1Map])
    refine hsA_bind hpos1 fun ps1 hps1 => ?_
    refine hsA_bind (fvGen_ok 20 5 9 (by decide) (t := 20) c M _ rs1 hrs1Rep [] ps1 _ gate hg) fun fs hfs => ?_
    refine hsA_bind (fpGenHorner10_5_ok c M _ ps1 gate hg) fun es hes => ?_
    refine hsA_bind (hsA_chkEqsG hg fs es) fun _ hEq => ?_
    refine hsA_bind (hsA_of_hs (hs_foldsCG _ s1)) fun σf hσf => ?_
    refine hsA_bind (hsA_of_hs (sc2_runsSumL (M := M) (by decide : 2 ≤ 64) 9 a1Sum σf)) fun sr ⟨hsrl, hsr⟩ => ?_
    refine hsA_bind (hsA_of_hs (hs_g2Zero s1)) fun z hz => ?_
    refine hsA_bind (hsA_of_hs (hs_mleG hz 9 _ sr.1
      (fun j => (((List.range 517).map fun j => ld2 (a1Sc + 2 * j)).map (ev2 M)).getD j 0)
      fun j _ => Lvm6.QC.ev2_getD (Lvm6.QC.ev2_of_zero hz) _ j)) fun mv hmv => ?_
    refine hsA_bind (hw1 c M ⟨hPre, hrs0Rep, hc0Rep, hp0Ws⟩ _ rs1 hrs1Rep hrs1Len sr.1 hsrl gate hg) fun wv hwv => ?_
    refine hsA_bind (hsA_of_hs (hs_g2Mul wv mv sr.2)) fun e he => ?_
    refine hsA_bind (hsA_g2Assert e gate hg) fun _ hE => hsA_pure ?_
    have hf1 := hfs (Lvm6.Whir.fPos finLeaf4Std.Fv qv1) hps1
    have hf2 := hes (Lvm6.Whir.fPos finLeaf4Std.Fv qv1) hps1
    have hcond : ∀ k : Fin 20, finLeaf4Std.fv rs1 (Lvm6.Whir.fPos finLeaf4Std.Fv qv1) rows1 k =
        (finLeaf4Std.Fv.fpoly sc1 Lvm6.Whir.lane0).eval
          (finLeaf4Std.Fv.dom (Lvm6.Whir.fPos finLeaf4Std.Fv qv1 k)) := by
      have hl1 : fs.length = es.length := by
        have a1 := congrArg List.length hf1
        have a2 := congrArg List.length hf2
        simp only [List.length_map, List.length_ofFn, show finLeaf4Std.Fv.t = 20 from rfl] at a1 a2; omega
      have h := hEq hl1
      rw [hf1, hf2, ← hsc1Eq] at h
      have h' := List.ofFn_injective h
      intro k
      have hk := congrFun h' k
      exact hk
    refine ⟨hcond, ?_⟩
    have hσfEq : Lvm6.Whir.foldsC 5 rs1
        (Lvm6.Whir.gluedCSum (Lvm6.Whir.foldsC 7 rs0 cl.2)
          o0Out.y o0Out.y' o0Out.lam o0Out.cSum) = ev2 M σf := by
      rw [hσf rs1 hrs1Rep, hrs1Len, hs1]
    have hchk := hsr (Lvm6.Whir.wFolds Lvm6.Whir.WtE 5 rs1
        (wGlueE2Std_2L 9 5 13 27 22 (Lvm6.Whir.wFolds Lvm6.Whir.WtE 7 rs0 (w₀4 cl)) o0Out)).2
      (Lvm6.Whir.mleL (Lvm6.Whir.msgOf 9 sc1)) []
      (Lvm6.Whir.foldsC 5 rs1
        (Lvm6.Whir.gluedCSum (Lvm6.Whir.foldsC 7 rs0 cl.2)
          o0Out.y o0Out.y' o0Out.lam o0Out.cSum))
    obtain ⟨b, hbV, hbEq⟩ := afterV_of_runsO_bl hchk hp1Sum hn1Sum he1Sum
    have hbTrue : b = true := by
      rw [hbEq hσfEq, List.nil_append, decide_eq_true_iff, ← hwv]
      have hm : Lvm6.Whir.mleL (Lvm6.Whir.msgOf 9 sc1) (sr.1.map (ev2 M)) = ev2 M mv := by
        rw [hmv, ← hsc1Eq]; rfl
      rw [hm]
      have h0 : ev2 M wv * ev2 M mv + ev2 M sr.2 = 0 := by
        rw [← ev2_mul he, Lvm6.QC.ev2_of_zero hE]
      linear_combination h0 - ev2 M sr.2 * Lvm6.QC.two_E2
    subst hbTrue
    exact hbV
  obtain ⟨hcond, hsumV⟩ := hsA_of_ok hMain hOk
  -- 3. Assemble `afterV` of `lad4PStd` step-by-step on the concatenated value list!
  set mid := if isPure then midPure4Std else midLeaf4Std
  have hL0Eq : mid.L = midLeaf4Std.L := by cases isPure <;> rfl
  have hps0Eq' : (List.range o0.t).map (fun j => posL6 P ws (o0.pd0 + j / o0.per) (j % o0.per * o0.h) o0.h) =
      List.ofFn fun k => (Lvm6.Whir.qPos mid.L qv0 k : ℕ) := by
    rw [hL0Eq]; exact hps0Eq
  dsimp only
  rw [hwd0, hwd1]
  unfold lad4PStd
  have hrds0 : Lvm6.Whir.roundsPT Lvm6.Whir.chalE2T mid.Tf 7 =
      Lvm6.Whir.roundsP Lvm6.Whir.chalE2 16 7 := by
    have : mid.Tf = 2 ^ (64 - 16) := by cases isPure <;> decide
    rw [this]; exact roundsPT_eq_roundsP4 16 (by decide) 7
  have hrds1 : Lvm6.Whir.roundsPT Lvm6.Whir.chalE2T finLeaf4Std.Tf 5 =
      Lvm6.Whir.roundsP Lvm6.Whir.chalE2 16 5 := by
    have : finLeaf4Std.Tf = 2 ^ (64 - 16) := by decide
    rw [this]; exact roundsPT_eq_roundsP4 16 (by decide) 5
  have hgrp0 : Lvm6.Whir.chalE2T.grpT mid.TQ mid.L.kq = Lvm6.Whir.chalE2.grp 21 5 := by
    have h1 : mid.TQ = 2 ^ (64 - 21) := by cases isPure <;> decide
    have h2 : mid.L.kq = 5 := by cases isPure <;> rfl
    rw [h1, h2]; exact Lvm6.grp6T_two_pow (by decide) 5
  have hlam0 : Lvm6.Whir.chalE2T.grpT mid.TLam 0 = Lvm6.Whir.chalE2.grp 16 0 := by
    have h1 : mid.TLam = 2 ^ (64 - 16) := by cases isPure <;> decide
    rw [h1]; exact Lvm6.grp6T_two_pow (by decide) 0
  have hgrp1 : Lvm6.Whir.chalE2T.grpT finLeaf4Std.Tq finLeaf4Std.Fv.kq = Lvm6.Whir.chalE2.grp 20 3 := by
    have h1 : finLeaf4Std.Tq = 2 ^ (64 - 20) := by decide
    have h2 : finLeaf4Std.Fv.kq = 3 := rfl
    rw [h1, h2]; exact Lvm6.grp6T_two_pow (by decide) 3
  have hMidHt : mid.ht = 20 := by cases isPure <;> rfl
  have hMidWd : mid.wd = 64 := by cases isPure <;> rfl
  have hMidI : mid.i = 0 := by cases isPure <;> rfl
  have hMidNh : mid.L.nh = 7 := by cases isPure <;> rfl
  have h27 : mid.L.ko + 1 + mid.L.ko = 27 := by cases isPure <;> rfl
  rw [hrds0]
  simp only [List.append_assoc]
  rw [afterV_bind_append _ hrs0V]
  unfold tailP2_4ary
  rw [hMidHt, hMidWd, hMidI, hMidNh, hgrp0, hlam0]
  have hbindA : ∀ {α β γ : Type} (p : VerifierProgram α) (f : α → VerifierProgram β) (g : β → VerifierProgram γ),
      ((p >>= f) >>= g) = (p >>= fun a => f a >>= g) := fun _ _ _ => bind_assoc ..
  have hHiB' : afterV (Lvm6.Whir.readFs Lvm6.Whir.chalE2 7 >>= fun hi =>
      Lvm6.Whir.chalE2T.sep >>= fun _ => pure hi) v0HiB = some (.ret hi0) := hhi0V
  have hHiB2 : afterV (Lvm6.Whir.readFs Lvm6.Whir.chalE2T.toChalIface 7 >>= fun hi =>
      Lvm6.Whir.chalE2T.sep >>= fun _ => pure hi) v0HiB = some (.ret hi0) := by
    rw [Lvm6.Whir.chalE2T_toChal]; exact hHiB'
  -- Reassociate `tailP2_4ary` prefix `[readFs; sep]`
  have hStep1 : afterV
      ((Lvm6.Whir.readFs Lvm6.Whir.chalE2T.toChalIface 7 >>= fun hi =>
        Lvm6.Whir.chalE2T.sep >>= fun _ =>
        VerifierProgram.readCommitment 20 64 >>= fun _ =>
        draws4E2 (mid.L.ko + 1 + mid.L.ko) >>= fun zv =>
        Lvm6.Whir.readF Lvm6.Whir.chalE2T.toChalIface >>= fun y =>
        Lvm6.Whir.readF Lvm6.Whir.chalE2T.toChalIface >>= fun y' =>
        Lvm6.Whir.chalE2.grp 21 5 >>= fun qv =>
        Lvm6.Whir.chalE2.grp 16 0 >>= fun lv =>
        VerifierProgram.queryOpenings 0 (List.ofFn fun k => (Lvm6.Whir.qPos mid.L qv k : ℕ)) >>= fun rows =>
        VerifierProgram.ret
          (⟨hi, (Lvm6.Whir.ood2Split mid.L (Lvm6.Whir.gv zv)).1, (Lvm6.Whir.ood2Split mid.L (Lvm6.Whir.gv zv)).2,
            y, y', Lvm6.Whir.qPos mid.L qv, lv.getD 0 0,
            ∑ k : Fin mid.L.t, (lv.getD 0 0) ^ ((k : ℕ) + 3) * mid.vals rs0 hi (Lvm6.Whir.qPos mid.L qv) rows k⟩ :
            Lvm6.Whir.TailOut2 E2 mid.L.ko mid.L.t (2 ^ 22))) >>= fun o =>
        Lvm6.Whir.finPS Lvm6.Whir.WtE Lvm6.Whir.chalE2T finLeaf4Std.Fv finLeaf4Std.Tf
          finLeaf4Std.Tq finLeaf4Std.i 5 finLeaf4Std.fv finLeaf4Std.chk
          (mid.wGlue (Lvm6.Whir.wFolds Lvm6.Whir.WtE 7 rs0 (w₀4 cl)) o)
          (Lvm6.Whir.gluedCSum (Lvm6.Whir.foldsC 7 rs0 cl.2) o.y o.y' o.lam o.cSum))
      (v0HiB ++ [.cap 20 64] ++ v0OodY ++ v0Pos ++ v0Lam ++
        [V.Val.rows 0 ((List.range o0.t).map fun j => posL6 P ws (o0.pd0 + j / o0.per) (j % o0.per * o0.h) o0.h) rows0] ++
        (v1Rnd ++ v1ScB ++ v1Pos ++
          [V.Val.rows 1 ((List.range o1.t).map fun j => posL6 P ws (o1.pd0 + j / o1.per) (j % o1.per * o1.h) o1.h) rows1] ++
          v1Sum)) = some (.ret true) := by
    have hvp_assoc : ∀ {α β γ : Type} (p : VerifierProgram α) (f : α → VerifierProgram β) (g : β → VerifierProgram γ),
        (p >>= f) >>= g = p >>= fun x => f x >>= g := by
      intro α β γ p f g
      induction p with
      | ret a => rfl
      | fail => rfl
      | read k ih => exact congrArg VerifierProgram.read (funext ih)
      | sample k ih => exact congrArg VerifierProgram.sample (funext ih)
      | commit ht w k ih => exact congrArg (VerifierProgram.commit ht w) ih
      | query i ps k ih => exact congrArg (VerifierProgram.query i ps) (funext ih)
      | grind b k ih => exact congrArg (VerifierProgram.grind b) ih
    have hvp_pure : ∀ {α β : Type} (x : α) (f : α → VerifierProgram β),
        (pure x >>= f) = f x := fun _ _ => rfl
    have hre1 : ∀ (K : List E2 → VerifierProgram Bool),
        (Lvm6.Whir.readFs Lvm6.Whir.chalE2T.toChalIface 7 >>= fun hi =>
          Lvm6.Whir.chalE2T.sep >>= fun _ => K hi) =
        ((Lvm6.Whir.readFs Lvm6.Whir.chalE2T.toChalIface 7 >>= fun hi =>
          Lvm6.Whir.chalE2T.sep >>= fun _ => pure hi) >>= K) := fun K => by
      simp only [hvp_assoc, hvp_pure]
    have hre2 : ∀ (K : List E2 → E2 → E2 → VerifierProgram Bool),
        (draws4E2 27 >>= fun zv => e2Read >>= fun y => e2Read >>= fun y' => K zv y y') =
        ((draws4E2 27 >>= fun zv => e2Read >>= fun y => e2Read >>= fun y' => pure (zv, y, y')) >>=
          fun p => K p.1 p.2.1 p.2.2) := fun K => by
      simp only [hvp_assoc, hvp_pure]
    simp only [hbindA, List.append_assoc]
    rw [hre1, afterV_bind_append _ hHiB2]
    rw [afterV_bind_append _ (afterV_commit 20 64)]
    rw [h27, Lvm6.Whir.chalE2T_toChal]
    show afterV (draws4E2 27 >>= fun zv => e2Read >>= fun y => e2Read >>= fun y' => _) _ = _
    rw [hre2, afterV_bind_append _ hOodV]
    rw [afterV_bind_append _ hqv0V, afterV_bind_append _ hlv0V, ← hps0Eq']
    rw [afterV_bind_append _ (afterV_query 0 _ rows0)]
    change afterV (Lvm6.Whir.finPS Lvm6.Whir.WtE Lvm6.Whir.chalE2T finLeaf4Std.Fv finLeaf4Std.Tf
      finLeaf4Std.Tq finLeaf4Std.i 5 finLeaf4Std.fv finLeaf4Std.chk _ _) _ = _
    unfold Lvm6.Whir.finPS
    rw [hrds1, hgrp1, afterV_bind_append _ hrs1V]
    have hScB2 : afterV (Lvm6.Whir.readFs Lvm6.Whir.chalE2T.toChalIface 517 >>= fun s =>
        Lvm6.Whir.chalE2T.sep >>= fun _ => pure s) v1ScB = some (.ret sc1) := by
      rw [Lvm6.Whir.chalE2T_toChal]; exact hsc1V
    have hre3 : ∀ (K : List E2 → VerifierProgram Bool),
        (Lvm6.Whir.readFs Lvm6.Whir.chalE2T.toChalIface 517 >>= fun s =>
          Lvm6.Whir.chalE2T.sep >>= fun _ => K s) =
        ((Lvm6.Whir.readFs Lvm6.Whir.chalE2T.toChalIface 517 >>= fun s =>
          Lvm6.Whir.chalE2T.sep >>= fun _ => pure s) >>= K) := fun K => by
      simp only [hvp_assoc, hvp_pure]
    show afterV (Lvm6.Whir.readFs Lvm6.Whir.chalE2T.toChalIface 517 >>= fun s =>
        Lvm6.Whir.chalE2T.sep >>= fun _ => _) _ = _
    rw [hre3, afterV_bind_append _ hScB2, afterV_bind_append _ hqv1V, ← hps1Eq,
      show finLeaf4Std.i = 1 from rfl,
      afterV_bind_append _ (afterV_query 1 _ rows1)]
    rw [ite_eq_left (show ∀ k : Fin finLeaf4Std.Fv.t, _ from hcond)]
    cases isPure with
    | false => exact hsumV
    | true => exact hsumV
  simpa only [List.append_assoc] using hStep1

/-! ### 4c.5. 2-Child `Pure4` Claim Weights (`cM2G_okN`, `sflat2ClaimG_okN`, `sig2ClaimG_okN`, `reg2ClaimG_okN`) -/

private theorem cM2G_okN (Pre : Mem → Prop) (lam rho' : List E2) (v : E2) (lc ρc : List C2)
    (h : ∀ M, Pre M → lc.map (ev2 M) = lam ∧ ρc.map (ev2 M) = rho') :
    ClaimsAtN 21 Pre
      [(fun pt => ∑ p ∈ (Finset.range 17 ×ˢ Finset.range 2) ×ˢ Finset.range 1590,
          (eqAtF lam p.1.1 * eqAtF [rho'.getD 11 0] p.1.2 * eqAtF (rho'.take 11) p.2) *
            eqPt (bitsF (17 * p.2 + p.1.1 + 2 ^ 15 * (10 + p.1.2)) 21) pt, v)]
      (wSingle (cM2G 21 15 5 nBlkLeaf4_t8 lc ρc)) := by
  intro c M hP x hx gate _
  obtain ⟨hl, hr⟩ := h M hP
  have h1590 : nBlkLeaf4_t8 = 1590 := plans4_static_facts.2.2.2.2.2.2.2.2.2.2.1
  unfold wSingle cM2G
  rw [h1590]
  refine hsA_of_hs (hs_bind (hs_bind (hs_g2Zero _) fun z hz => hs_bind (hs_g2Const 1 z) fun one hone =>
    have ho2 : ev2 M one = 1 := by simp [ev2, hone]
    hs_bind (Lvm6.QC.hs_eqAtG hz ho2 _ _) fun eTop heTop =>
    hs_bind (Lvm6.QC.hs_eqPtG hz ho2 _ _) fun eHalf heHalf =>
    hs_bind (hs_g2Mul eTop eHalf z) fun sv hsv =>
    hs_bind (Lvm6.QC.hs_cmTabG hz ho2 _ _ lc 1590 17) fun t ht =>
    hs_mono (hs_g2Mul sv (t.getD 0 z) z) fun o ho => (?_ : ev2 M o =
      ∑ p ∈ (Finset.range 17 ×ˢ Finset.range 2) ×ˢ Finset.range 1590,
        (eqAtF lam p.1.1 * eqAtF [rho'.getD 11 0] p.1.2 * eqAtF (rho'.take 11) p.2) *
          eqPt (bitsF (17 * p.2 + p.1.1 + 2 ^ 15 * (10 + p.1.2)) 21) (x.map (ev2 M)))) fun o ho =>
    hs_pure (by simp [ho]))
  have hz2 : ev2 M z = 0 := Lvm6.QC.ev2_of_zero hz
  set pt := x.map (ev2 M)
  have hptLen : pt.length = 21 := by simp [pt, hx]
  have hcm := Lvm6.QC.ev2_getD_tab ht (by norm_num : 0 < 72) z
  have hsum : ∑ p ∈ (Finset.range 17 ×ˢ Finset.range 2) ×ˢ Finset.range 1590,
      (eqAtF lam p.1.1 * eqAtF [rho'.getD 11 0] p.1.2 * eqAtF (rho'.take 11) p.2) *
        eqPt (bitsF (17 * p.2 + p.1.1 + 2 ^ 15 * (10 + p.1.2)) 21) pt =
      eqAtF ((pt.take 21).drop 16) 5 * eqPt [rho'.getD 11 0] [pt.getD 15 0] *
        Lvm6.QC.cmTab (rho'.take 11) lam (pt.take 15) 1590 17 0 := by
    have hre : ∑ p ∈ (Finset.range 17 ×ˢ Finset.range 2) ×ˢ Finset.range 1590,
        (eqAtF lam p.1.1 * eqAtF [rho'.getD 11 0] p.1.2 * eqAtF (rho'.take 11) p.2) *
          eqPt (bitsF (17 * p.2 + p.1.1 + 2 ^ 15 * (10 + p.1.2)) 21) pt =
        ∑ b ∈ Finset.range 2, eqAtF [rho'.getD 11 0] b *
          ∑ i ∈ Finset.range 17 ×ˢ Finset.range 1590,
            eqAtF lam i.1 * eqAtF (rho'.take 11) i.2 *
              eqPt (bitsF (17 * i.2 + i.1 + 2 ^ 15 * (10 + b)) 21) pt := by
      rw [Finset.sum_product, Finset.sum_product, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_product, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hre]
    have hinner : ∀ b ∈ Finset.range 2,
        eqAtF [rho'.getD 11 0] b *
          ∑ i ∈ Finset.range 17 ×ˢ Finset.range 1590,
            eqAtF lam i.1 * eqAtF (rho'.take 11) i.2 *
              eqPt (bitsF (17 * i.2 + i.1 + 2 ^ 15 * (10 + b)) 21) pt =
        (eqAtF ((pt.take 21).drop 16) 5 * Lvm6.QC.cmTab (rho'.take 11) lam (pt.take 15) 1590 17 0) *
          (eqAtF [rho'.getD 11 0] b * eqAtF [pt.getD 15 0] b) := fun b hb => by
      have hb2 := Finset.mem_range.mp hb
      rw [Lvm6.QC.cMW_eqG 21 15 (10 + b) 1590 (by norm_num) lam (rho'.take 11) pt,
        Lvm6.QC.eqAtF_aligned (m := 1) (t := 10) (i := b) (by decide) hb2 ((pt.take 21).drop 15)]
      have hd16 : ((pt.take 21).drop 15).drop 1 = (pt.take 21).drop 16 := by simp [List.drop_drop]
      have ht15 : (pt.take 21).take 15 = pt.take 15 := by rw [List.take_take, Nat.min_eq_left (by decide)]
      have ht1 : ((pt.take 21).drop 15).take 1 = [pt.getD 15 0] := by
        rw [List.take_of_length_le (le_of_eq hptLen)]
        have hlt15 : 15 < pt.length := by omega
        rw [List.drop_eq_getElem_cons hlt15, List.take_succ_cons, List.take_zero, List.getD_eq_getElem _ _ hlt15]
      rw [hd16, ht15, ht1, show 10 / 2 ^ 1 = 5 by decide]
      ring
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
    have hsum2 := Lvm6.QC.sum_eqAtF_mul_le [rho'.getD 11 0] [pt.getD 15 0] le_rfl
    simp only [List.length_singleton, pow_one] at hsum2
    rw [hsum2, Lvm6.QC.eqEvalF_eq_eqPt]
    ring
  rw [hsum, ev2_mul ho, ev2_mul hsv, hz2, add_zero, add_zero, heTop, heHalf, hcm]
  simp only [List.map_cons, List.map_nil, List.map_take, List.map_drop, Lvm6.QC.ev2_getD hz2, hl, hr, pt]

private theorem yregsSorted_mem {rs : List YReg} (hs : yregsSorted rs = true) :
    ∀ r ∈ rs, r.base % 2 ^ r.log = 0 ∧ r.base + 2 ^ r.log ≤ 2 ^ yVars := by
  induction rs with
  | nil => intro _ hr; cases hr
  | cons a tl ih =>
    cases tl with
    | nil =>
      intro r hr
      simp only [List.mem_singleton] at hr; subst hr
      simp only [yregsSorted, decide_eq_true_eq] at hs; exact hs
    | cons b tl' =>
      simp only [yregsSorted, Bool.and_eq_true, decide_eq_true_eq] at hs
      intro r hr
      have ih' := ih hs.2
      rcases List.mem_cons.mp hr with rfl | htl
      · have hb := ih' b List.mem_cons_self
        exact ⟨hs.1.1, by omega⟩
      · exact ih' r htl

private theorem yregs_log_le_21 {lay : Lay} {Q : Program} (hok : lay.okB Q = true) :
    ∀ r ∈ lay.yregs, r.log ≤ 21 := by
  have hys : yregsSorted lay.yregs = true := by
    simp only [Lay.okB, Bool.and_eq_true] at hok; exact hok.1.1.1.1.2
  intro r hr
  have hle : 2 ^ r.log ≤ 2 ^ 21 := by
    have h1 := (yregsSorted_mem hys r hr).2
    rw [show yVars = 21 from rfl] at h1
    omega
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle

private theorem comRegAff4 {copy : ℕ} {isB2 : Bool} {ti : TInst6}
    (hcomW : ti.comW = regW6 (regTgt4 copy isB2 ti.lay) ti.lay .com)
    (hdisj : yDisjB ti.lay.yregs = true)
    (hcomReg : ti.lay.yregs.filter (fun r => r.src == .com) = [⟨0, 19, .com⟩]) :
    Lvm6.QC.RegAff ti .com ti.comW (regsOf4 copy isB2 ti.lay .com) := by
  refine ⟨by simp only [regsOf4, List.map_map]; exact (List.map_id' _).symm, fun p hp => ?_⟩
  simp only [regsOf4, hcomReg, List.map_cons, List.map_nil, List.mem_singleton] at hp
  subst hp
  have hmem : (⟨0, 19, .com⟩ : YReg) ∈ ti.lay.yregs :=
    (List.mem_filter.mp (hcomReg ▸ List.mem_singleton_self _)).1
  refine ⟨Nat.zero_mod _, ?_, fun i hi => ?_⟩
  · simp only [regTgt4, Nat.add_zero, Nat.mul_mod_left]
  · rw [hcomW, regW6_affine _ hdisj hmem rfl hi]

private theorem sflatWeight4_eq {copy : ℕ} {isB2 : Bool} {ti : TInst6}
    (hok : ti.Ok) (hdisj : yDisjB ti.lay.yregs = true)
    (hsfW : ti.sflatW = regW6 (regTgt4 copy isB2 ti.lay) ti.lay .sflat)
    (hsfReg : ti.lay.yregs.filter (fun r => r.src == .sflat) = [⟨regBase6 ti.lay .sflat, Lvm6.Ty.relayRounds, .sflat⟩])
    {ry X : List E2} (hry : ry.length = 21) (hX : X.length = 21) :
    regWeight4 ti .sflat ry X =
      (eqPt (ry.take 15) (X.take 15) * (1 + ry.getD 15 0)) *
        (eqAtF (ry.drop 16) (sflatBgOf ti.lay / 2 ^ 16) * eqAtF (X.drop 15) (if copy = 0 then 10 else 11)) := by
  set bs := regBase6 ti.lay .sflat
  have hbsEq : sflatBgOf ti.lay = bs := by simp [Lvm6.Node.Dep.sflatBgOf, hsfReg]
  have hmem : (⟨bs, Lvm6.Ty.relayRounds, .sflat⟩ : YReg) ∈ ti.lay.yregs :=
    (List.mem_filter.mp (hsfReg ▸ List.mem_singleton_self _)).1
  have hbs16 : bs % 2 ^ 16 = 0 := by simpa [Lvm6.Ty.relayRounds] using Lvm6.QD.ok_aligned hok _ hmem
  have hbs15 : bs % 2 ^ 15 = 0 := by omega
  have hrel : Lvm6.Ty.relayRounds = 16 := rfl
  unfold regWeight4; dsimp only
  rw [Lvm6.QD.regSumW_filter, hsfReg]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hrel, Lvm6.QK.lsum_range']
  have hsplit : ∑ i ∈ Finset.range (2 ^ 16),
      (if bs + i - bs < 2 ^ 15 then eqAtF ry (bs + i) * eqPt (bitsF (ti.sflatW (bs + i)) 21) X else 0) =
      ∑ i ∈ Finset.range (2 ^ 15), eqAtF ry (bs + i) * eqAtF X ((if copy = 0 then 10 else 11) * 2 ^ 15 + i) := by
    rw [show (2 ^ 16 : ℕ) = 2 ^ 15 + 2 ^ 15 by decide, Finset.sum_range_add]
    have hhi : ∑ i ∈ Finset.range (2 ^ 15),
        (if bs + (2 ^ 15 + i) - bs < 2 ^ 15 then
          eqAtF ry (bs + (2 ^ 15 + i)) * eqPt (bitsF (ti.sflatW (bs + (2 ^ 15 + i))) 21) X else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [ite_eq_right (by omega)]
    rw [hhi, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi15 := Finset.mem_range.mp hi
    rw [ite_eq_left (by omega), hsfW,
      regW6_affine _ hdisj hmem rfl (lt_of_lt_of_le hi15 (by decide : 2 ^ 15 ≤ 2 ^ Lvm6.Ty.relayRounds))]
    simp only [regTgt4]
    rw [Lvm6.QC.eqPt_comm, Lvm6.QC.eqPt_bitsF, List.take_of_length_le (le_of_eq hX)]
  rw [hsplit, ← Lvm6.QK.lsum_range']
  have hrt := Lvm6.QC.regTerm_eq ry X (fun y => (if copy = 0 then 10 else 11) * 2 ^ 15 + (y - bs))
    (lg := 15) (b := bs) (t := (if copy = 0 then 10 else 11) * 2 ^ 15)
    hbs15 (Nat.mul_mod_left _ _) (fun i _ => by omega) (by omega)
  have hrt' : ((List.range (2 ^ 15)).map fun i => eqAtF ry (bs + i) *
        eqAtF X ((if copy = 0 then 10 else 11) * 2 ^ 15 + i)).sum =
      eqAtF (ry.drop 15) (bs / 2 ^ 15) * eqAtF (X.drop 15) (if copy = 0 then 10 else 11) *
        eqPt (ry.take 15) (X.take 15) := by
    have h1 : ∀ i < 2 ^ 15, (if copy = 0 then 10 else 11) * 2 ^ 15 + (bs + i - bs) =
        (if copy = 0 then 10 else 11) * 2 ^ 15 + i := fun i _ => by omega
    have h2 : ((List.range (2 ^ 15)).map fun i => eqAtF ry (bs + i) *
        eqAtF X ((if copy = 0 then 10 else 11) * 2 ^ 15 + i)) =
      ((List.range (2 ^ 15)).map fun i => eqAtF ry (bs + i) *
        eqAtF X ((if copy = 0 then 10 else 11) * 2 ^ 15 + (bs + i - bs))) :=
      List.map_congr_left fun i hi => by rw [h1 i (List.mem_range.mp hi)]
    rw [h2, hrt, Nat.mul_div_cancel _ (by decide : 0 < 2 ^ 15), Lvm6.QC.eqEvalF_eq_eqPt]
  rw [hrt', hbsEq]
  have hd15 : ry.drop 15 = ry.getD 15 0 :: ry.drop 16 := by
    have hlt : 15 < ry.length := by omega
    rw [List.drop_eq_getElem_cons hlt, List.getD_eq_getElem _ _ hlt]
  have hdiv : bs / 2 ^ 15 = 2 * (bs / 2 ^ 16) := by omega
  have hev : ∀ (a : E2) (tl : List E2) (k : ℕ), eqAtF (a :: tl) (2 * k) = (1 + a) * eqAtF tl k := fun a tl k => by
    conv_lhs => rw [E2V.eqAtF]
    simp [Nat.mul_mod_right, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  rw [hd15, hdiv, hev]
  ring

private theorem sflat2ClaimG_okN (Pre : Mem → Prop) (lyL lyP : Lay)
    (hSL : StaticOkLeaf4At lyL) (hSP : StaticOkPure4At lyL lyP)
    (isB2 : Bool) (ry22 : List E2) (hry22 : ry22.length = 22) (v : E2)
    (rYc : List C2) (tYc isB2C : C2)
    (h : ∀ M, Pre M → rYc.map (ev2 M) = ry22.take 21 ∧ ev2 M tYc = ry22.getD 21 0 ∧
      ev2 M isB2C = if isB2 then 1 else 0) :
    ClaimsAtN 21 Pre [reg2Claim4 lyL lyP isB2 .sflat ry22 v]
      (wSingle (sflat2ClaimG rYc tYc isB2C (sflatBgOf lyL) (sflatBgOf lyP))) := by
  intro c M hP x hx gate _
  obtain ⟨hrY, htY, hisB2⟩ := h M hP
  unfold wSingle sflat2ClaimG
  refine hsA_of_hs (hs_bind (hs_bind (hs_g2Zero _) fun z hz => hs_bind (hs_g2Const 1 z) fun one hone =>
    have ho2 : ev2 M one = 1 := by simp [ev2, hone]
    hs_bind (Lvm6.QC.hs_eqPtG hz ho2 _ _) fun eLo heLo =>
    hs_bind (hs_g2Add one _) fun e15 he15 =>
    hs_bind (hs_g2Mul eLo e15 z) fun base hbase =>
    hs_bind (Lvm6.QC.hs_eqAtG hz ho2 _ _) fun eBsL heBsL =>
    hs_bind (Lvm6.QC.hs_eqAtG hz ho2 _ _) fun eBsP heBsP =>
    hs_bind (hs_g2Add eBsL eBsP) fun dBs hdBs =>
    hs_bind (hs_g2Mul isB2C dBs eBsL) fun eBs0 heBs0 =>
    hs_bind (Lvm6.QC.hs_eqAtG hz ho2 _ _) fun eX0 heX0 =>
    hs_bind (Lvm6.QC.hs_eqAtG hz ho2 _ _) fun eX1 heX1 =>
    hs_bind (hs_g2Mul eBs0 eX0 z) fun c0 hc0 =>
    hs_bind (hs_g2Mul eBsL eX1 z) fun c1 hc1 =>
    hs_bind (hs_g2Add one tYc) fun nty hnty =>
    hs_bind (hs_g2Mul nty c0 z) fun w0 hw0 =>
    hs_bind (hs_g2Mul tYc c1 w0) fun w01 hw01 =>
    hs_mono (hs_g2Mul base w01 z) fun o ho => (?_ : ev2 M o =
      (reg2Claim4 lyL lyP isB2 .sflat ry22 v).1 (x.map (ev2 M)))) fun o ho =>
    hs_pure (by simp [ho]))
  have hz2 : ev2 M z = 0 := Lvm6.QC.ev2_of_zero hz
  have ho2 : ev2 M one = 1 := by simp [ev2, hone]
  set ry := ry22.take 21
  set ty := ry22.getD 21 0
  set X := x.map (ev2 M)
  have hryL : ry.length = 21 := by simp [ry, hry22]
  have hXL : X.length = 21 := by simp [X, hx]
  have htiL1Ok : (tiLeaf4At 1 lyL).Ok := ⟨hSL.lay, by
    rw [Lvm6.Ty.src?_eq]; exact (Lvm6.Ty.src?_eq (tiLeaf4Of lyL) _).symm.trans hSL.one⟩
  have hwL0 := sflatWeight4_eq (copy := 0) (isB2 := false) (ti := tiLeaf4At 0 lyL)
    (tiLeaf4Of_ok hSL) hSL.disj rfl hSL.sflatReg hryL hXL
  have hwL1 := sflatWeight4_eq (copy := 1) (isB2 := false) (ti := tiLeaf4At 1 lyL)
    htiL1Ok hSL.disj rfl hSL.sflatReg hryL hXL
  have hwP0 := sflatWeight4_eq (copy := 0) (isB2 := true) (ti := tiPure4Of lyL lyP)
    (tiPure4Of_ok hSP) hSP.disj rfl hSP.sflatReg hryL hXL
  have heBs0' : ev2 M eBs0 = if isB2 then eqAtF (ry.drop 16) (sflatBgOf lyP / 2 ^ 16)
      else eqAtF (ry.drop 16) (sflatBgOf lyL / 2 ^ 16) := by
    rw [ev2_mul heBs0, ev2_add hdBs, hisB2, heBsL, heBsP, List.map_drop, hrY]
    cases isB2
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add]
    · simp only [↓reduceIte, one_mul]
      linear_combination eqAtF (ry.drop 16) (sflatBgOf lyL / 2 ^ 16) * CharTwo.two_eq_zero (R := E2)
  change ev2 M o = (1 + ty) * regWeight4 (if isB2 then tiPure4Of lyL lyP else tiLeaf4At 0 lyL) .sflat ry X +
      ty * regWeight4 (tiLeaf4At 1 lyL) .sflat ry X
  rw [ev2_mul ho, ev2_mul hbase, ev2_mul hw01, ev2_mul hw0, ev2_mul hc0, ev2_mul hc1,
    ev2_add he15, ev2_add hnty, hz2, ho2, add_zero, add_zero, add_zero, add_zero,
    heLo, heBs0', heBsL, heX0, heX1, Lvm6.QC.ev2_getD hz2, List.map_take, List.map_take,
    List.map_drop, List.map_drop, hrY, htY]
  have hXEq : x.map (ev2 M) = X := rfl
  rw [hXEq]
  simp only [show (tiLeaf4At 0 lyL).lay = lyL from rfl, show (tiLeaf4At 1 lyL).lay = lyL from rfl,
    show (tiPure4Of lyL lyP).lay = lyP from rfl] at hwL0 hwL1 hwP0
  cases isB2
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hwL0, hwL1]; simp only [↓reduceIte, show ¬ (1 = 0) by decide]; ring
  · simp only [↓reduceIte]
    rw [hwP0, hwL1]; simp only [↓reduceIte, show ¬ (1 = 0) by decide]; ring

private theorem sigWeight4_eq {copy : ℕ} {isB2 : Bool} {ti : TInst6}
    (hok : ti.Ok) (hdisj : yDisjB ti.lay.yregs = true)
    (hsgW : ti.sigmaW = regW6 (regTgt4 copy isB2 ti.lay) ti.lay .sigma)
    (hsgReg : ti.lay.yregs.filter (fun r => r.src == .sigma) = [⟨regBase6 ti.lay .sigma, Lvm6.QD.sigLog, .sigma⟩])
    {ry X : List E2} (hry : ry.length = 21) (hX : X.length = 21) :
    regWeight4 ti .sigma ry X =
      eqPt (ry.take 11) (X.take 11) *
        (eqAtF (ry.drop 11) (sigBgOf ti.lay / 2 ^ 11) * eqAtF (X.drop 11) (if copy = 0 then 174 else 190)) := by
  set bg := regBase6 ti.lay .sigma
  have hbgEq : sigBgOf ti.lay = bg := by simp [Lvm6.Node.Dep.sigBgOf, hsgReg]
  have hmem : (⟨bg, Lvm6.QD.sigLog, .sigma⟩ : YReg) ∈ ti.lay.yregs :=
    (List.mem_filter.mp (hsgReg ▸ List.mem_singleton_self _)).1
  have hbg11 : bg % 2 ^ 11 = 0 := by simpa [Lvm6.QD.sigLog] using Lvm6.QD.ok_aligned hok _ hmem
  have hlog : Lvm6.QD.sigLog = 11 := rfl
  unfold regWeight4; dsimp only
  rw [Lvm6.QD.regSumW_filter, hsgReg]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hlog]
  have hmap : ((List.range (2 ^ 11)).map fun i => eqAtF ry (bg + i) * eqPt (bitsF (ti.sigmaW (bg + i)) 21) X) =
      ((List.range (2 ^ 11)).map fun i => eqAtF ry (bg + i) *
        eqAtF X ((if copy = 0 then 174 else 190) * 2 ^ 11 + (bg + i - bg))) :=
    List.map_congr_left fun i hi => by
      have hi11 := List.mem_range.mp hi
      rw [hsgW, regW6_affine _ hdisj hmem rfl hi11]
      simp only [regTgt4, Nat.add_sub_cancel_left]
      rw [Lvm6.QC.eqPt_comm, Lvm6.QC.eqPt_bitsF, List.take_of_length_le (le_of_eq hX)]
  rw [hmap, Lvm6.QC.regTerm_eq ry X (fun y => (if copy = 0 then 174 else 190) * 2 ^ 11 + (y - bg))
      (lg := 11) (b := bg) (t := (if copy = 0 then 174 else 190) * 2 ^ 11)
      hbg11 (Nat.mul_mod_left _ _) (fun i _ => by omega) (by omega),
    Nat.mul_div_cancel _ (by decide : 0 < 2 ^ 11), Lvm6.QC.eqEvalF_eq_eqPt, hbgEq]
  ring

private theorem sig2ClaimG_okN (Pre : Mem → Prop) (lyL lyP : Lay)
    (hSL : StaticOkLeaf4At lyL) (hSP : StaticOkPure4At lyL lyP)
    (isB2 : Bool) (ry22 : List E2) (hry22 : ry22.length = 22) (v : E2)
    (rYc : List C2) (tYc isB2C : C2)
    (h : ∀ M, Pre M → rYc.map (ev2 M) = ry22.take 21 ∧ ev2 M tYc = ry22.getD 21 0 ∧
      ev2 M isB2C = if isB2 then 1 else 0) :
    ClaimsAtN 21 Pre [reg2Claim4 lyL lyP isB2 .sigma ry22 v]
      (wSingle (sig2ClaimG rYc tYc isB2C (sigBgOf lyL) (sigBgOf lyP))) := by
  intro c M hP x hx gate _
  obtain ⟨hrY, htY, hisB2⟩ := h M hP
  unfold wSingle sig2ClaimG
  refine hsA_of_hs (hs_bind (hs_bind (hs_g2Zero _) fun z hz => hs_bind (hs_g2Const 1 z) fun one hone =>
    have ho2 : ev2 M one = 1 := by simp [ev2, hone]
    hs_bind (Lvm6.QC.hs_eqPtG hz ho2 _ _) fun eLo heLo =>
    hs_bind (Lvm6.QC.hs_eqAtG hz ho2 _ _) fun eBgL heBgL =>
    hs_bind (Lvm6.QC.hs_eqAtG hz ho2 _ _) fun eBgP heBgP =>
    hs_bind (hs_g2Add eBgL eBgP) fun dBg hdBg =>
    hs_bind (hs_g2Mul isB2C dBg eBgL) fun eBg0 heBg0 =>
    hs_bind (Lvm6.QC.hs_eqAtG hz ho2 _ _) fun eX0 heX0 =>
    hs_bind (Lvm6.QC.hs_eqAtG hz ho2 _ _) fun eX1 heX1 =>
    hs_bind (hs_g2Mul eBg0 eX0 z) fun c0 hc0 =>
    hs_bind (hs_g2Mul eBgL eX1 z) fun c1 hc1 =>
    hs_bind (hs_g2Add one tYc) fun nty hnty =>
    hs_bind (hs_g2Mul nty c0 z) fun w0 hw0 =>
    hs_bind (hs_g2Mul tYc c1 w0) fun w01 hw01 =>
    hs_mono (hs_g2Mul eLo w01 z) fun o ho => (?_ : ev2 M o =
      (reg2Claim4 lyL lyP isB2 .sigma ry22 v).1 (x.map (ev2 M)))) fun o ho =>
    hs_pure (by simp [ho]))
  have hz2 : ev2 M z = 0 := Lvm6.QC.ev2_of_zero hz
  have ho2 : ev2 M one = 1 := by simp [ev2, hone]
  set ry := ry22.take 21
  set ty := ry22.getD 21 0
  set X := x.map (ev2 M)
  have hryL : ry.length = 21 := by simp [ry, hry22]
  have hXL : X.length = 21 := by simp [X, hx]
  have htiL1Ok : (tiLeaf4At 1 lyL).Ok := ⟨hSL.lay, by
    rw [Lvm6.Ty.src?_eq]; exact (Lvm6.Ty.src?_eq (tiLeaf4Of lyL) _).symm.trans hSL.one⟩
  have hwL0 := sigWeight4_eq (copy := 0) (isB2 := false) (ti := tiLeaf4At 0 lyL)
    (tiLeaf4Of_ok hSL) hSL.disj rfl hSL.sigmaReg hryL hXL
  have hwL1 := sigWeight4_eq (copy := 1) (isB2 := false) (ti := tiLeaf4At 1 lyL)
    htiL1Ok hSL.disj rfl hSL.sigmaReg hryL hXL
  have hwP0 := sigWeight4_eq (copy := 0) (isB2 := true) (ti := tiPure4Of lyL lyP)
    (tiPure4Of_ok hSP) hSP.disj rfl hSP.sigmaReg hryL hXL
  have heBg0' : ev2 M eBg0 = if isB2 then eqAtF (ry.drop 11) (sigBgOf lyP / 2 ^ 11)
      else eqAtF (ry.drop 11) (sigBgOf lyL / 2 ^ 11) := by
    rw [ev2_mul heBg0, ev2_add hdBg, hisB2, heBgL, heBgP, List.map_drop, hrY]
    cases isB2
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add]
    · simp only [↓reduceIte, one_mul]
      linear_combination eqAtF (ry.drop 11) (sigBgOf lyL / 2 ^ 11) * CharTwo.two_eq_zero (R := E2)
  change ev2 M o = (1 + ty) * regWeight4 (if isB2 then tiPure4Of lyL lyP else tiLeaf4At 0 lyL) .sigma ry X +
      ty * regWeight4 (tiLeaf4At 1 lyL) .sigma ry X
  rw [ev2_mul ho, ev2_mul hw01, ev2_mul hw0, ev2_mul hc0, ev2_mul hc1, ev2_add hnty,
    hz2, ho2, add_zero, add_zero, add_zero, add_zero,
    heLo, heBg0', heBgL, heX0, heX1, List.map_take, List.map_take, List.map_drop, List.map_drop, hrY, htY]
  have hXEq : x.map (ev2 M) = X := rfl
  rw [hXEq]
  simp only [show (tiLeaf4At 0 lyL).lay = lyL from rfl, show (tiLeaf4At 1 lyL).lay = lyL from rfl,
    show (tiPure4Of lyL lyP).lay = lyP from rfl] at hwL0 hwL1 hwP0
  cases isB2
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hwL0, hwL1]; simp only [↓reduceIte, show ¬ (1 = 0) by decide]; ring
  · simp only [↓reduceIte]
    rw [hwP0, hwL1]; simp only [↓reduceIte, show ¬ (1 = 0) by decide]; ring

private theorem regWeight4_eq_regClaimE {ti : TInst6} {s : YSrc} (hs : s = .com ∨ s = .ks)
    {ry X : List E2} (hX : X.length = 21) (v : E2) :
    regWeight4 ti s ry X = (Lvm6.Ty.regClaimE ti s (if s = .com then ti.comW else ti.ksW) ry v).1 X := by
  unfold Lvm6.Ty.regClaimE Lvm6.Ty.regSumT; dsimp only
  rcases hs with rfl | rfl
  · simp only [regWeight4, ↓reduceIte]
    exact Lvm6.Ty.regSumW_congr ti _ fun _ _ _ _ _ => by
      rw [Lvm6.QC.eqPt_comm, Lvm6.QC.eqPt_bitsF, List.take_of_length_le (le_of_eq hX)]
  · simp only [regWeight4, show ¬ (YSrc.ks = YSrc.com) by decide, ↓reduceIte]
    exact Lvm6.Ty.regSumW_congr ti _ fun _ _ _ _ _ => by
      rw [Lvm6.QC.eqPt_comm, Lvm6.QC.eqPt_bitsF, List.take_of_length_le (le_of_eq hX)]

private theorem reg2ClaimG_okN (Pre : Mem → Prop) (lyL lyP : Lay)
    (hSL : StaticOkLeaf4At lyL) (hSP : StaticOkPure4At lyL lyP)
    (s : YSrc) (hs : s = .com ∨ s = .ks)
    (hAffL0 : Lvm6.QC.RegAff (tiLeaf4At 0 lyL) s (if s = .com then (tiLeaf4At 0 lyL).comW else (tiLeaf4At 0 lyL).ksW)
      (regsOf4 0 false lyL s))
    (hAffP0 : Lvm6.QC.RegAff (tiPure4Of lyL lyP) s (if s = .com then (tiPure4Of lyL lyP).comW else (tiPure4Of lyL lyP).ksW)
      (regsOf4 0 true lyP s))
    (hAffL1 : Lvm6.QC.RegAff (tiLeaf4At 1 lyL) s (if s = .com then (tiLeaf4At 1 lyL).comW else (tiLeaf4At 1 lyL).ksW)
      (regsOf4 1 false lyL s))
    (isB2 : Bool) (ry22 : List E2) (hry22 : ry22.length = 22) (v : E2)
    (rYc : List C2) (tYc isB2C : C2)
    (h : ∀ M, Pre M → rYc.map (ev2 M) = ry22.take 21 ∧ ev2 M tYc = ry22.getD 21 0 ∧
      ev2 M isB2C = if isB2 then 1 else 0) :
    ClaimsAtN 21 Pre [reg2Claim4 lyL lyP isB2 s ry22 v]
      (wSingle (reg2ClaimG rYc tYc isB2C
        (Lvm6.QC.regQs (regsOf4 0 false lyL s))
        (Lvm6.QC.regQs (regsOf4 0 true lyP s))
        (Lvm6.QC.regQs (regsOf4 1 false lyL s)))) := by
  intro c M hP x hx gate hg
  obtain ⟨hrY, htY, hisB2⟩ := h M hP
  set ry := ry22.take 21
  set ty := ry22.getD 21 0
  set X := x.map (ev2 M)
  have hryL : ry.length = 21 := by simp [ry, hry22]
  have hXL : X.length = 21 := by simp [X, hx]
  have hrLogL : ∀ copy isB2' (p : YReg × ℕ), p ∈ regsOf4 copy isB2' lyL s → p.1.log ≤ ry.length := by
    intro copy isB2' p hp
    simp only [regsOf4, List.mem_map, List.mem_filter] at hp
    obtain ⟨r, ⟨hr, _⟩, rfl⟩ := hp
    rw [hryL]; exact yregs_log_le_21 hSL.lay r hr
  have hrLogP : ∀ p ∈ regsOf4 0 true lyP s, p.1.log ≤ ry.length := by
    intro p hp
    simp only [regsOf4, List.mem_map, List.mem_filter] at hp
    obtain ⟨r, ⟨hr, _⟩, rfl⟩ := hp
    rw [hryL]; exact yregs_log_le_21 hSP.lay r hr
  have hRegL0 := Lvm6.QC.regClaim_ok Pre (tiLeaf4At 0 lyL) s _ (regsOf4 0 false lyL s) hAffL0 rYc ry v
    (hrLogL 0 false) (fun M' hP' => (h M' hP').1) c M hP x gate hg
  have hRegP0 := Lvm6.QC.regClaim_ok Pre (tiPure4Of lyL lyP) s _ (regsOf4 0 true lyP s) hAffP0 rYc ry v
    hrLogP (fun M' hP' => (h M' hP').1) c M hP x gate hg
  have hRegL1 := Lvm6.QC.regClaim_ok Pre (tiLeaf4At 1 lyL) s _ (regsOf4 1 false lyL s) hAffL1 rYc ry v
    (hrLogL 1 false) (fun M' hP' => (h M' hP').1) c M hP x gate hg
  unfold wSingle reg2ClaimG
  refine hsA_bind (hsA_bind (hsA_of_hs (hs_g2Zero _)) fun z hz => hsA_bind (hsA_of_hs (hs_g2Const 1 z)) fun one hone =>
    hsA_bind hRegL0 fun w0L hw0L => hsA_bind hRegP0 fun w0P hw0P =>
    hsA_bind (hsA_of_hs (hs_g2Add w0L w0P)) fun d0 hd0 =>
    hsA_bind (hsA_of_hs (hs_g2Mul isB2C d0 w0L)) fun w0 hw0 =>
    hsA_bind hRegL1 fun w1 hw1 =>
    hsA_bind (hsA_of_hs (hs_g2Add one tYc)) fun nty hnty =>
    hsA_bind (hsA_of_hs (hs_g2Mul nty w0 z)) fun t0 ht0 =>
    hsA_mono (hsA_of_hs (hs_g2Mul tYc w1 t0)) fun o ho => (?_ : ev2 M o =
      (reg2Claim4 lyL lyP isB2 s ry22 v).1 (x.map (ev2 M)))) fun o ho =>
    hsA_pure (by simp [ho, X])
  have hz2 : ev2 M z = 0 := Lvm6.QC.ev2_of_zero hz
  have ho2 : ev2 M one = 1 := by simp [ev2, hone]
  show ev2 M o = (1 + ty) * regWeight4 (if isB2 then tiPure4Of lyL lyP else tiLeaf4At 0 lyL) s ry X +
      ty * regWeight4 (tiLeaf4At 1 lyL) s ry X
  rw [ev2_mul ho, ev2_mul ht0, ev2_mul hw0, ev2_add hd0, ev2_add hnty, hz2, ho2, add_zero, htY, hisB2,
    hw0L, hw0P, hw1, ← regWeight4_eq_regClaimE hs hXL v, ← regWeight4_eq_regClaimE hs hXL v,
    ← regWeight4_eq_regClaimE hs hXL v]
  cases isB2
  · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add]; ring
  · simp only [↓reduceIte, one_mul]
    linear_combination (1 + ty) * regWeight4 (tiLeaf4At 0 lyL) s ry X * CharTwo.two_eq_zero (R := E2)


end Lvm6.Inner4Ary.Node
