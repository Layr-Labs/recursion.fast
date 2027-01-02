import Child76Glue
import Child76Suffix
import Sponge76Folds
namespace Trial.Entry.Child76.Refine
open Packed674 Packed674.Unified Packed674.Unified.Terminal
open Trial.Replay (plan)
open RecursionFast LeanVM.Parameters Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V Lvm.QSig Lvm.QLink
open Lvm6 Lvm6.Q Lvm6.QK Lvm6.QC Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Node.Asm Lvm6.Node.BitsS
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Rel Lvm6.Inner4Ary.Phases
open Lvm6.Inner4Ary.Link4 Lvm6.Inner4Ary.SpD8 Lvm6.Inner4Ary.Ty2 Lvm6.Inner4Ary.Whir4Ext Lvm6.Inner4Ary.Node
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 30000
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol hiding Digest
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Cost (geo itree isp ity iring iopen)
open Lvm.Bits Lvm.BitsTab Lvm.Wots Lvm.KSponge
open private Lvm6.Inner4Ary.Node.afterV_commit from InnerNodeOpening
open private Lvm6.Inner4Ary.Node.afterV_query from InnerNodeOpening
open private Lvm6.Inner4Ary.Node.afterV_of_runsO_bl from InnerNodeOpening
open private Lvm6.Inner4Ary.Node.hsA_of_ok from InnerNodeOpening
private theorem qPos_initial (qv : List E2) (k : Fin 31) :
    (Lvm6.Whir.qPos Ladder.initial.L qv k : ℕ) =
      (Lvm6.Whir.posE2 22 5 7 31 (by decide) (by decide) (fun j => qv.getD j 0) k : ℕ) := rfl
private theorem fPos_lastStd (qv : List E2) (k : Fin 20) :
    (Lvm6.Whir.fPos Ladder.lastStd.Fv qv k : ℕ) =
      (Lvm6.Whir.posE2 20 6 4 20 (by decide) (by decide) (fun j => qv.getD j 0) k : ℕ) := rfl
set_option maxHeartbeats 2400000 in
theorem opening_after {c : Ctx} {M : Mem} {P : List PE6} {os : List Open4Q} {ws : List Word}
    (hplan : plan4OkB P os = true) (hsz : hashedLen6 P ≤ 8 * ws.length)
    (hM : ∀ j < ws.length, M.k j = laneK ws j)
    (pa pb : Array Nat) (gate : Cell) (hg : gate.val M = 1)
    (a0Rnd a0Hi a0B a0Ood a0Y a0Pos a0Lam a1Rnd a1Sc a1B a1Pos a1Sum : ℕ)
    (o0 o1 : Open4Q) (ho0t : o0.t = 31) (ho0h : o0.h = 22) (ho0per : o0.per = 5) (ho0row : o0.row = 776)
    (ho0pd : o0.pd0 + 7 ≤ P.length)
    (ho1t : o1.t = 20) (ho1h : o1.h = 20) (ho1per : o1.per = 6) (ho1row : o1.row = 1024)
    (ho1pd : o1.pd0 + 4 ≤ P.length)
    (aPos : pa.toList = (List.range o0.t).map fun j => posL6 P ws (o0.pd0 + j / o0.per) (j % o0.per * o0.h) o0.h)
    (bPos : pb.toList = (List.range o1.t).map fun j => posL6 P ws (o1.pd0 + j / o1.per) (j % o1.per * o1.h) o1.h)
    (evals : Evaluations M pa pb a0Hi a1Sc)
    (cl : StackClaim6) (hclMA : cl.Multiaffine 22) (σc : C2) (hσ : ev2 M σc = cl.2)
    (w0 : List RndC → List C2 → Cell → BM C2) (Pre : Mem → Prop) (hPre : Pre M)
    (hw0 : WAt (ℓ := 7) Pre (weight cl) w0)
    (pL0 : Ptr)
    (hOk : Ok c M (openingProgram pa pb gate σc w0 a0Rnd a0Hi a0Ood a0Y a0Pos a0Lam a1Rnd a1Sc a1Pos a1Sum
      o0 o1 (eLane6 P o0.i0) (eLane6 P o1.i0)) pL0)
    {v0Rnd v0HiB v0OodY v0Pos v0Lam v1Rnd v1ScB v1Pos v1Sum : List V.Val}
    (hp0Rnd : PowLay M (layItems (Lvm6.rep 7 [.E 4, .G 16, .D 1]) a0Rnd))
    (hn0Rnd : NoRows v0Rnd) (he0Rnd : EvMatch M (layItems (Lvm6.rep 7 [.E 4, .G 16, .D 1]) a0Rnd) (v0Rnd.map toEv))
    (hp0HiB : PowLay M (layItems [.E 7, .B] a0Hi))
    (hn0HiB : NoRows v0HiB) (he0HiB : EvMatch M (layItems [.E 7, .B] a0Hi) (v0HiB.map toEv))
    (ha0B : a0B = a0Hi + 14)
    (hp0OodY : PowLay M (layItems [.D 30, .E 2] a0Ood))
    (hn0OodY : NoRows v0OodY) (he0OodY : EvMatch M (layItems [.D 30, .E 2] a0Ood) (v0OodY.map toEv))
    (ha0Y : a0Y = a0Ood + 9 * 30)
    (hp0Pos : PowLay M (layItems [.G 20, .D 6] a0Pos))
    (hn0Pos : NoRows v0Pos) (he0Pos : EvMatch M (layItems [.G 20, .D 6] a0Pos) (v0Pos.map toEv))
    (hans0 : ∀ j < 7, ev2 M (ansAt a0Pos j) = e2OfE (Lvm.FS.chalOf (Lvm.Replay.aOf (decode6 P ws) (o0.pd0 + j))))
    (hp0Lam : PowLay M (layItems [.G 16] a0Lam))
    (hn0Lam : NoRows v0Lam) (he0Lam : EvMatch M (layItems [.G 16] a0Lam) (v0Lam.map toEv))
    (hp1Rnd : PowLay M (layItems (Lvm6.rep 6 [.E 4, .G 16, .D 1]) a1Rnd))
    (hn1Rnd : NoRows v1Rnd) (he1Rnd : EvMatch M (layItems (Lvm6.rep 6 [.E 4, .G 16, .D 1]) a1Rnd) (v1Rnd.map toEv))
    (hp1ScB : PowLay M (layItems [.E 518, .B] a1Sc))
    (hn1ScB : NoRows v1ScB) (he1ScB : EvMatch M (layItems [.E 518, .B] a1Sc) (v1ScB.map toEv))
    (ha1B : a1B = a1Sc + 2 * 518)
    (hp1Pos : PowLay M (layItems [.G 20, .D 3] a1Pos))
    (hn1Pos : NoRows v1Pos) (he1Pos : EvMatch M (layItems [.G 20, .D 3] a1Pos) (v1Pos.map toEv))
    (hans1 : ∀ j < 4, ev2 M (ansAt a1Pos j) = e2OfE (Lvm.FS.chalOf (Lvm.Replay.aOf (decode6 P ws) (o1.pd0 + j))))
    (hp1Sum : PowLay M (layItems (Lvm6.rep 9 (Lvm6.rnd 2 2)) a1Sum))
    (hn1Sum : NoRows v1Sum) (he1Sum : EvMatch M (layItems (Lvm6.rep 9 (Lvm6.rnd 2 2)) a1Sum) (v1Sum.map toEv)) :
    let v0Open := [V.Val.rows 0 ((List.range o0.t).map fun j => posL6 P ws (o0.pd0 + j / o0.per) (j % o0.per * o0.h) o0.h)
      (rowsOf M (canonOpenRows4 o0 (o0.row / 8) (eLane6 P o0.i0 + 1)))]
    let v1Open := [V.Val.rows 1 ((List.range o1.t).map fun j => posL6 P ws (o1.pd0 + j / o1.per) (j % o1.per * o1.h) o1.h)
      (rowsOf M (canonOpenRows4 o1 (o1.row / 8) (eLane6 P o1.i0 + 1)))]
    afterV (lad4PStd (Ladder.initial) Ladder.lastStd (weight cl) cl.2)
      (v0Rnd ++ v0HiB ++ [.cap 20 128] ++ v0OodY ++ v0Pos ++ v0Lam ++ v0Open ++
       v1Rnd ++ v1ScB ++ v1Pos ++ v1Open ++ v1Sum) = some (.ret true) := by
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
  have hR0 : RunsO M (bl (layItems (Lvm6.rep 7 [.E 4, .G 16, .D 1]) a0Rnd))
      (Lvm6.Whir.roundsP Lvm6.Whir.chalE2 16 7) (RndsRep M (roundsCells 7 a0Rnd)) := by
    rw [hRndLay]; exact runsO_roundsP M (by decide) 7 a0Rnd
  obtain ⟨rs0, hrs0V, hrs0Rep⟩ := Lvm6.Inner4Ary.Node.afterV_of_runsO_bl hR0 hp0Rnd hn0Rnd he0Rnd
  have hrs0Len : rs0.length = 7 := by rw [← hrs0Rep.length_eq]; simp [roundsCells]
  have hHiBLay : bl (layItems [.E 7, .B] a0Hi) = bl (layItems [.E 7] a0Hi) ++ [.b (.d a0B 0)] := by
    rw [ha0B]; simp [layItems, bl]
  have hHiB : RunsO M (bl (layItems [.E 7, .B] a0Hi))
      (Lvm6.Whir.readFs Lvm6.Whir.chalE2 7 >>= fun hi => Lvm6.Whir.chalE2T.sep >>= fun _ => pure hi)
      (· = ((List.range 7).map fun j => ld2 (a0Hi + 2 * j)).map (ev2 M)) := by
    rw [hHiBLay]
    refine runsO_bind (runsO_readFs M 7 a0Hi) fun hi hhi =>
      runsO_bind (runsO_sep M a0B) fun _ _ => runsO_pure (by rw [hhi, List.map_map]; rfl)
  obtain ⟨hi0, hhi0V, hhi0Eq⟩ := Lvm6.Inner4Ary.Node.afterV_of_runsO_bl hHiB hp0HiB hn0HiB he0HiB
  have hOodLay : layItems [.D 30, .E 2] a0Ood =
      layItems [.D 30] a0Ood ++ (layItems [.E 1] a0Y ++ (layItems [.E 1] (a0Y + 2) ++ [])) := by
    rw [ha0Y]
    simp only [layItems, List.append_nil, List.range_succ, List.range_zero,
      List.nil_append, List.map_singleton, List.cons_append]
    rfl
  have hOodR : Runs M (layItems [.D 30, .E 2] a0Ood)
      (draws4E2 29 >>= fun zv => e2Read >>= fun y => e2Read >>= fun y' => pure (zv, y, y'))
      (· = (draws M a0Ood 30, ev2 M (ld2 a0Y), ev2 M (ld2 (a0Y + 2)))) := by
    rw [hOodLay]
    refine runs_bind (runs_draws4E2 M 29 a0Ood) fun zv hzv =>
      runs_bind (runs_e2Read' M a0Y) fun y hy =>
        runs_bind (runs_e2Read' M (a0Y + 2)) fun y' hy' => runs_pure (by rw [hzv, hy, hy'])
  obtain ⟨⟨zv0, y0, y0'⟩, hOodV, hOodEq⟩ := afterV_of_runs hOodR hp0OodY hn0OodY he0OodY
  have hzv0Eq : zv0 = draws M a0Ood 30 := congrArg Prod.fst hOodEq
  have hy0Eq : y0 = ev2 M (ld2 a0Y) := congrArg (fun p => p.2.1) hOodEq
  have hy0'Eq : y0' = ev2 M (ld2 (a0Y + 2)) := congrArg (fun p => p.2.2) hOodEq
  have hPos0R : RunsO M (bl (layItems [.G 20, .D 6] a0Pos)) (Lvm6.Whir.chalE2.grp 20 6)
      (fun qv => qv = ev2 M (ld2 (a0Pos + 1)) :: draws M (a0Pos + 10) 6) :=
    runsO_ground M (by decide) 6 a0Pos
  obtain ⟨qv0, hqv0V, hqv0Eq⟩ := Lvm6.Inner4Ary.Node.afterV_of_runsO_bl hPos0R hp0Pos hn0Pos he0Pos
  have hLam0Lay : bl (layItems [.G 16] a0Lam) = bl (layItems [.G 16, .D 0] a0Lam) := by
    simp [layItems, bl]
  have hLam0R : RunsO M (bl (layItems [.G 16] a0Lam)) (Lvm6.Whir.chalE2.grp 16 0)
      (fun lv => lv = [ev2 M (ld2 (a0Lam + 1))]) := by
    rw [hLam0Lay]; simpa [draws] using runsO_ground M (by decide) 0 a0Lam
  obtain ⟨lv0, hlv0V, hlv0Eq⟩ := Lvm6.Inner4Ary.Node.afterV_of_runsO_bl hLam0R hp0Lam hn0Lam he0Lam
  have hR1 : RunsO M (bl (layItems (Lvm6.rep 6 [.E 4, .G 16, .D 1]) a1Rnd))
      (Lvm6.Whir.roundsP Lvm6.Whir.chalE2 16 6) (RndsRep M (roundsCells 6 a1Rnd)) := by
    rw [hRndLay]; exact runsO_roundsP M (by decide) 6 a1Rnd
  obtain ⟨rs1, hrs1V, hrs1Rep⟩ := Lvm6.Inner4Ary.Node.afterV_of_runsO_bl hR1 hp1Rnd hn1Rnd he1Rnd
  have hrs1Len : rs1.length = 6 := by rw [← hrs1Rep.length_eq]; simp [roundsCells]
  have hScBLay : bl (layItems [.E 518, .B] a1Sc) = bl (layItems [.E 518] a1Sc) ++ [.b (.d a1B 0)] := by
    rw [ha1B]; simp [layItems, bl]
  have hScB : RunsO M (bl (layItems [.E 518, .B] a1Sc))
      (Lvm6.Whir.readFs Lvm6.Whir.chalE2 518 >>= fun s => Lvm6.Whir.chalE2T.sep >>= fun _ => pure s)
      (· = ((List.range 518).map fun j => ld2 (a1Sc + 2 * j)).map (ev2 M)) := by
    rw [hScBLay]
    refine runsO_bind (runsO_readFs M 518 a1Sc) fun s hs =>
      runsO_bind (runsO_sep M a1B) fun _ _ => runsO_pure (by rw [hs, List.map_map]; rfl)
  obtain ⟨sc1, hsc1V, hsc1Eq⟩ := Lvm6.Inner4Ary.Node.afterV_of_runsO_bl hScB hp1ScB hn1ScB he1ScB
  have hPos1R : RunsO M (bl (layItems [.G 20, .D 3] a1Pos)) (Lvm6.Whir.chalE2.grp 20 3)
      (fun qv => qv = ev2 M (ld2 (a1Pos + 1)) :: draws M (a1Pos + 10) 3) :=
    runsO_ground M (by decide) 3 a1Pos
  obtain ⟨qv1, hqv1V, hqv1Eq⟩ := Lvm6.Inner4Ary.Node.afterV_of_runsO_bl hPos1R hp1Pos hn1Pos he1Pos
  have hPos0Map : (fun j : Fin 7 => ev2 M (ansAt a0Pos j)) = (fun j : Fin 7 => qv0.getD j 0) := by
    funext j; exact (ground_ans hqv0Eq (j := j) (by omega)).symm
  have hPos1Map : (fun j : Fin 4 => ev2 M (ansAt a1Pos j)) = (fun j : Fin 4 => qv1.getD j 0) := by
    funext j; exact (ground_ans hqv1Eq (j := j) (by omega)).symm
  have hps0Eq : (List.range o0.t).map (fun j => posL6 P ws (o0.pd0 + j / o0.per) (j % o0.per * o0.h) o0.h) =
      List.ofFn fun k => (Lvm6.Whir.qPos Ladder.initial.L qv0 k : ℕ) := by
    rw [ho0t, ho0h, ho0per]
    have h1 := posL6_eq_posE2 hplan hsz hM (h := 22) (c := 5) (kq := 6) (t := 31) (pd0 := o0.pd0) (aPos := a0Pos)
      (by decide) (by decide) (by decide) ho0pd hans0
    rw [h1]
    exact congrArg List.ofFn (funext fun k => by rw [qPos_initial, hPos0Map])
  have hps1Eq : (List.range o1.t).map (fun j => posL6 P ws (o1.pd0 + j / o1.per) (j % o1.per * o1.h) o1.h) =
      List.ofFn fun k => (Lvm6.Whir.fPos Ladder.lastStd.Fv qv1 k : ℕ) := by
    rw [ho1t, ho1h, ho1per]
    have h1 := posL6_eq_posE2 hplan hsz hM (h := 20) (c := 6) (kq := 3) (t := 20) (pd0 := o1.pd0) (aPos := a1Pos)
      (by decide) (by decide) (by decide) ho1pd hans1
    rw [h1]
    exact congrArg List.ofFn (funext fun k => by rw [fPos_lastStd, hPos1Map])
  set rows0 := rowsOf M (canonOpenRows4 o0 97 (eLane6 P o0.i0 + 1))
  set rows1 := rowsOf M (canonOpenRows4 o1 128 (eLane6 P o1.i0 + 1))
  have hwd0 : o0.row / 8 = 97 := by rw [ho0row]
  have hwd1 : o1.row / 8 = 128 := by rw [ho1row]
  set lam0 : E2 := lv0.getD 0 0
  have hlam0Eq : lam0 = ev2 M (ansAt a0Lam 0) := by rw [show lam0 = lv0.getD 0 0 from rfl, hlv0Eq]; rfl
  set valsFn0 := vals4KStd Ladder.lane 22 7 15 (by norm_num) rs0
  set o0Out : Lvm6.Whir.TailOut2 E2 14 31 (2 ^ 22) :=
    ⟨hi0, (Lvm6.Whir.ood2Split Ladder.initial.L (Lvm6.Whir.gv zv0)).1,
      (Lvm6.Whir.ood2Split Ladder.initial.L (Lvm6.Whir.gv zv0)).2, y0, y0',
      Lvm6.Whir.qPos Ladder.initial.L qv0, lam0,
      ∑ k : Fin 31, lam0 ^ ((k : ℕ) + 3) * valsFn0 hi0 (Lvm6.Whir.qPos Ladder.initial.L qv0) rows0 k⟩
  have hMain :
      HsA c M
        (openingProgram pa pb gate σc w0 a0Rnd a0Hi a0Ood a0Y a0Pos a0Lam a1Rnd a1Sc a1Pos a1Sum
          o0 o1 (eLane6 P o0.i0) (eLane6 P o1.i0))
        (fun _ =>
          (∀ k : Fin 20, Ladder.lastStd.fv rs1 (Lvm6.Whir.fPos Ladder.lastStd.Fv qv1) rows1 k =
            (Ladder.lastStd.Fv.fpoly sc1 Lvm6.Whir.lane0).eval
              (Ladder.lastStd.Fv.dom (Lvm6.Whir.fPos Ladder.lastStd.Fv qv1 k))) ∧
          afterV (Ladder.lastStd.chk
            (Lvm6.Whir.wFolds Lvm6.Whir.WtE 6 rs1
              (wGlueE2Std_2L 9 6 14 31 22 (Lvm6.Whir.wFolds Lvm6.Whir.WtE 7 rs0 (weight cl)) o0Out))
            (Lvm6.Whir.foldsC 6 rs1
              (Lvm6.Whir.gluedCSum (Lvm6.Whir.foldsC 7 rs0 cl.2)
                o0Out.y o0Out.y' o0Out.lam o0Out.cSum))
            sc1) v1Sum = some (.ret true)) := by
    unfold openingProgram
    have hL0Har :
        HsA c M
          (levelGenW4_2 (kq := 6) 7 14 o0.t (fun _ _ => pure []) (Trial.publicVals pa)
            a0Rnd a0Hi a0Ood a0Y a0Pos a0Lam o0 (eLane6 P o0.i0) 97 gate)
          (fun res => res.1 = roundsCells 7 a0Rnd ∧ Tail2Public pa M res.2.1 o0Out) := by
      unfold levelGenW4_2
      rw [roundsGen_eq]
      refine hsA_bind (hsA_pure (P := fun rc => rc = roundsCells 7 a0Rnd) rfl) fun rc hrc => ?_
      subst hrc
      refine hsA_bind (hsA_pure (P := fun ps : List Cell => ps = []) rfl) fun ps eq => ?_
      subst ps
      have hps := aPos.trans hps0Eq
      refine hsA_bind (publicVals_ok c M _ rs0 hrs0Rep pa _ hps _ _ gate hg (evals.high _ hps))
        fun r hr1 => hsA_pure ⟨rfl, ?_⟩
      rw [← hhi0Eq] at hr1
      have hz1 : ((List.range 15).map fun j => ld2 (a0Ood + 9 * j)).map (ev2 M) = List.ofFn o0Out.z := by
        apply List.ext_getElem (by simp)
        intro j hj1 hj2
        have hj14 : j < 15 := by simpa using hj1
        rw [List.getElem_ofFn]
        simp only [List.getElem_map, List.getElem_range, o0Out, Lvm6.Whir.ood2Split, Lvm6.Whir.gv,
          Fin.appendEquiv, Equiv.coe_fn_symm_mk, Fin.val_castAdd, hzv0Eq, draws,
          List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega : j < 30),
          Option.map_some, Option.getD_some]
      have hz2 : ((List.range 15).map fun j => ld2 (a0Ood + 9 * (15 + j))).map (ev2 M) = List.ofFn o0Out.z' := by
        apply List.ext_getElem (by simp)
        intro j hj1 hj2
        have hj14 : j < 15 := by simpa using hj1
        rw [List.getElem_ofFn]
        simp only [List.getElem_map, List.getElem_range, o0Out, Lvm6.Whir.ood2Split, Lvm6.Whir.gv,
          Fin.appendEquiv, Equiv.coe_fn_symm_mk, Fin.val_natAdd, hzv0Eq, draws,
          List.getD_eq_getElem?_getD, List.getElem?_map, show Ladder.initial.L.ko + 1 = 15 from rfl,
          List.getElem?_range (by omega : 15 + j < 30), Option.map_some, Option.getD_some]
      refine ⟨hhi0Eq.symm, hz1, hz2, hy0Eq.symm, hy0'Eq.symm, hps, hlam0Eq.symm, ?_, ?_⟩
      · show ∑ k : Fin 31, o0Out.lam ^ ((k : ℕ) + 3) * valsFn0 hi0 (Lvm6.Whir.qPos Ladder.initial.L qv0) rows0 k = _
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hr1, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
        rfl
      · have := congrArg List.length hr1
        simpa [show Ladder.initial.L.t = 31 from rfl] using this
    refine hsA_bind hL0Har fun ⟨r0, c0, p0⟩ ⟨hr0Eq, hc0Rep⟩ => ?_
    subst hr0Eq
    refine hsA_bind (claimGluePublic σc _ rs0 c0 o0Out hrs0Rep hc0Rep) fun s1 hs1 => ?_
    rw [hrs0Len, hσ] at hs1
    set w1 := Trial.glue pa w0 (roundsCells 7 a0Rnd) c0 p0
    have hw1 : WAt (ℓ := 6) (fun M' => Pre M' ∧ RndsRep M' (roundsCells 7 a0Rnd) rs0 ∧
        Tail2Public pa M' c0 o0Out)
        (wGlueE2Std_2L 9 6 14 31 22 (Lvm6.Whir.wFolds Lvm6.Whir.WtE 7 rs0 (weight cl)) o0Out) w1 :=
      gluePublic pa (ℓ := 7) (weight cl) Pre w0 ⟨rfl, MA_weight cl hclMA⟩ hw0 _ rs0 c0 o0Out p0 hrs0Len
    refine hsA_bind (P := fun _ => _) ?_ fun _ hfin => hsA_pure hfin
    unfold finGen4
    refine hsA_bind (hsA_pure (P := fun ps : List Cell => ps = []) rfl) fun ps1 eq => ?_
    have hps1 := bPos.trans hps1Eq
    refine hsA_bind (publicFinal_ok c M _ rs1 hrs1Rep pb _ hps1 _ gate hg) fun fs hf1 => ?_
    refine hsA_bind (hsA_pure (P := fun es => es = _) rfl) fun es hes => ?_
    have hf2 := evals.final _ hps1
    unfold FinalValues at hf2
    rw [← hes] at hf2
    refine hsA_bind (hsA_chkEqsG hg fs es) fun _ hEq => ?_
    refine hsA_bind (hsA_of_hs (hs_foldsCG _ s1)) fun σf hσf => ?_
    refine hsA_bind (hsA_of_hs (sc2_runsSumL (M := M) (by decide : 2 ≤ 64) 9 a1Sum σf)) fun sr ⟨hsrl, hsr⟩ => ?_
    refine hsA_bind (hsA_of_hs (hs_g2Zero s1)) fun z hz => ?_
    refine hsA_bind (hsA_of_hs (hs_mleG hz 9 _ sr.1
      (fun j => (((List.range 518).map fun j => ld2 (a1Sc + 2 * j)).map (ev2 M)).getD j 0)
      fun j _ => Lvm6.QC.ev2_getD (Lvm6.QC.ev2_of_zero hz) _ j)) fun mv hmv => ?_
    refine hsA_bind (hw1 c M ⟨hPre, hrs0Rep, hc0Rep⟩ _ rs1 hrs1Rep hrs1Len sr.1 hsrl gate hg) fun wv hwv => ?_
    refine hsA_bind (hsA_of_hs (hs_g2Mul wv mv sr.2)) fun e he => ?_
    refine hsA_bind (hsA_g2Assert e gate hg) fun _ hE => hsA_pure ?_
    have hcond : ∀ k : Fin 20, Ladder.lastStd.fv rs1 (Lvm6.Whir.fPos Ladder.lastStd.Fv qv1) rows1 k =
        (Ladder.lastStd.Fv.fpoly sc1 Lvm6.Whir.lane0).eval
          (Ladder.lastStd.Fv.dom (Lvm6.Whir.fPos Ladder.lastStd.Fv qv1 k)) := by
      have hl1 : fs.length = es.length := by
        have a1 := congrArg List.length hf1
        have a2 := congrArg List.length hf2
        simp only [List.length_map, List.length_ofFn] at a1 a2; omega
      have h := hEq hl1
      rw [hf1, hf2, ← hsc1Eq] at h
      have h' := List.ofFn_injective h
      intro k
      have hk := congrFun h' k
      exact hk
    refine ⟨hcond, ?_⟩
    have hσfEq : Lvm6.Whir.foldsC 6 rs1
        (Lvm6.Whir.gluedCSum (Lvm6.Whir.foldsC 7 rs0 cl.2)
          o0Out.y o0Out.y' o0Out.lam o0Out.cSum) = ev2 M σf := by
      rw [hσf rs1 hrs1Rep, hrs1Len, hs1]
    have hchk := hsr (Lvm6.Whir.wFolds Lvm6.Whir.WtE 6 rs1
        (wGlueE2Std_2L 9 6 14 31 22 (Lvm6.Whir.wFolds Lvm6.Whir.WtE 7 rs0 (weight cl)) o0Out)).2
      (Lvm6.Whir.mleL (Lvm6.Whir.msgOf 9 sc1)) []
      (Lvm6.Whir.foldsC 6 rs1
        (Lvm6.Whir.gluedCSum (Lvm6.Whir.foldsC 7 rs0 cl.2)
          o0Out.y o0Out.y' o0Out.lam o0Out.cSum))
    obtain ⟨b, hbV, hbEq⟩ := Lvm6.Inner4Ary.Node.afterV_of_runsO_bl hchk hp1Sum hn1Sum he1Sum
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
  obtain ⟨hcond, hsumV⟩ := Lvm6.Inner4Ary.Node.hsA_of_ok hMain hOk
  set mid := Ladder.initial
  have hL0Eq : mid.L = Ladder.initial.L := by rfl
  have hps0Eq' : (List.range o0.t).map (fun j => posL6 P ws (o0.pd0 + j / o0.per) (j % o0.per * o0.h) o0.h) =
      List.ofFn fun k => (Lvm6.Whir.qPos mid.L qv0 k : ℕ) := by
    rw [hL0Eq]; exact hps0Eq
  dsimp only
  rw [hwd0, hwd1]
  unfold lad4PStd
  have hrds0 : Lvm6.Whir.roundsPT Lvm6.Whir.chalE2T mid.Tf 7 =
      Lvm6.Whir.roundsP Lvm6.Whir.chalE2 16 7 := by
    have : mid.Tf = 2 ^ (64 - 16) := by decide
    rw [this]; exact roundsPT_eq_roundsP4 16 (by decide) 7
  have hrds1 : Lvm6.Whir.roundsPT Lvm6.Whir.chalE2T Ladder.lastStd.Tf 6 =
      Lvm6.Whir.roundsP Lvm6.Whir.chalE2 16 6 := by
    have : Ladder.lastStd.Tf = 2 ^ (64 - 16) := by decide
    rw [this]; exact roundsPT_eq_roundsP4 16 (by decide) 6
  have hgrp0 : Lvm6.Whir.chalE2T.grpT mid.TQ mid.L.kq = Lvm6.Whir.chalE2.grp 20 6 := by
    have h1 : mid.TQ = 2 ^ (64 - 20) := by decide
    have h2 : mid.L.kq = 6 := by rfl
    rw [h1, h2]; exact Lvm6.grp6T_two_pow (by decide) 6
  have hlam0 : Lvm6.Whir.chalE2T.grpT mid.TLam 0 = Lvm6.Whir.chalE2.grp 16 0 := by
    have h1 : mid.TLam = 2 ^ (64 - 16) := by decide
    rw [h1]; exact Lvm6.grp6T_two_pow (by decide) 0
  have hgrp1 : Lvm6.Whir.chalE2T.grpT Ladder.lastStd.Tq Ladder.lastStd.Fv.kq = Lvm6.Whir.chalE2.grp 20 3 := by
    have h1 : Ladder.lastStd.Tq = 2 ^ (64 - 20) := by decide
    have h2 : Ladder.lastStd.Fv.kq = 3 := rfl
    rw [h1, h2]; exact Lvm6.grp6T_two_pow (by decide) 3
  have hMidHt : mid.ht = 20 := by rfl
  have hMidWd : mid.wd = 128 := by rfl
  have hMidI : mid.i = 0 := by rfl
  have hMidNh : mid.L.nh = 7 := by rfl
  have h27 : mid.L.ko + 1 + mid.L.ko = 29 := by rfl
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
  have hStep1 : afterV
      ((Lvm6.Whir.readFs Lvm6.Whir.chalE2T.toChalIface 7 >>= fun hi =>
        Lvm6.Whir.chalE2T.sep >>= fun _ =>
        VerifierProgram.readCommitment 20 128 >>= fun _ =>
        draws4E2 (mid.L.ko + 1 + mid.L.ko) >>= fun zv =>
        Lvm6.Whir.readF Lvm6.Whir.chalE2T.toChalIface >>= fun y =>
        Lvm6.Whir.readF Lvm6.Whir.chalE2T.toChalIface >>= fun y' =>
        Lvm6.Whir.chalE2.grp 20 6 >>= fun qv =>
        Lvm6.Whir.chalE2.grp 16 0 >>= fun lv =>
        VerifierProgram.queryOpenings 0 (List.ofFn fun k => (Lvm6.Whir.qPos mid.L qv k : ℕ)) >>= fun rows =>
        VerifierProgram.ret
          (⟨hi, (Lvm6.Whir.ood2Split mid.L (Lvm6.Whir.gv zv)).1, (Lvm6.Whir.ood2Split mid.L (Lvm6.Whir.gv zv)).2,
            y, y', Lvm6.Whir.qPos mid.L qv, lv.getD 0 0,
            ∑ k : Fin mid.L.t, (lv.getD 0 0) ^ ((k : ℕ) + 3) * mid.vals rs0 hi (Lvm6.Whir.qPos mid.L qv) rows k⟩ :
            Lvm6.Whir.TailOut2 E2 mid.L.ko mid.L.t (2 ^ 22))) >>= fun o =>
        Lvm6.Whir.finPS Lvm6.Whir.WtE Lvm6.Whir.chalE2T Ladder.lastStd.Fv Ladder.lastStd.Tf
          Ladder.lastStd.Tq Ladder.lastStd.i 6 Ladder.lastStd.fv Ladder.lastStd.chk
          (mid.wGlue (Lvm6.Whir.wFolds Lvm6.Whir.WtE 7 rs0 (weight cl)) o)
          (Lvm6.Whir.gluedCSum (Lvm6.Whir.foldsC 7 rs0 cl.2) o.y o.y' o.lam o.cSum))
      (v0HiB ++ [.cap 20 128] ++ v0OodY ++ v0Pos ++ v0Lam ++
        [V.Val.rows 0 ((List.range o0.t).map fun j => posL6 P ws (o0.pd0 + j / o0.per) (j % o0.per * o0.h) o0.h) rows0] ++
        (v1Rnd ++ v1ScB ++ v1Pos ++
          [V.Val.rows 1 ((List.range o1.t).map fun j => posL6 P ws (o1.pd0 + j / o1.per) (j % o1.per * o1.h) o1.h) rows1] ++
          v1Sum)) = some (.ret true) := by
    have hre1 : ∀ (K : List E2 → VerifierProgram Bool),
        (Lvm6.Whir.readFs Lvm6.Whir.chalE2T.toChalIface 7 >>= fun hi =>
          Lvm6.Whir.chalE2T.sep >>= fun _ => K hi) =
        ((Lvm6.Whir.readFs Lvm6.Whir.chalE2T.toChalIface 7 >>= fun hi =>
          Lvm6.Whir.chalE2T.sep >>= fun _ => pure hi) >>= K) := fun K => by
      simp only [hbindA, pure_bind]
    have hre2 : ∀ (K : List E2 → E2 → E2 → VerifierProgram Bool),
        (draws4E2 29 >>= fun zv => e2Read >>= fun y => e2Read >>= fun y' => K zv y y') =
        ((draws4E2 29 >>= fun zv => e2Read >>= fun y => e2Read >>= fun y' => pure (zv, y, y')) >>=
          fun p => K p.1 p.2.1 p.2.2) := fun K => by
      simp only [hbindA, pure_bind]
    simp only [hbindA, List.append_assoc]
    rw [hre1, afterV_bind_append _ hHiB2]
    rw [afterV_bind_append _ (Lvm6.Inner4Ary.Node.afterV_commit 20 128)]
    rw [h27, Lvm6.Whir.chalE2T_toChal]
    show afterV (draws4E2 29 >>= fun zv => e2Read >>= fun y => e2Read >>= fun y' => _) _ = _
    rw [hre2, afterV_bind_append _ hOodV]
    rw [afterV_bind_append _ hqv0V, afterV_bind_append _ hlv0V, ← hps0Eq']
    rw [afterV_bind_append _ (Lvm6.Inner4Ary.Node.afterV_query 0 _ rows0)]
    change afterV (Lvm6.Whir.finPS Lvm6.Whir.WtE Lvm6.Whir.chalE2T Ladder.lastStd.Fv Ladder.lastStd.Tf
      Ladder.lastStd.Tq Ladder.lastStd.i 6 Ladder.lastStd.fv Ladder.lastStd.chk _ _) _ = _
    unfold Lvm6.Whir.finPS
    rw [hrds1, hgrp1, afterV_bind_append _ hrs1V]
    have hScB2 : afterV (Lvm6.Whir.readFs Lvm6.Whir.chalE2T.toChalIface 518 >>= fun s =>
        Lvm6.Whir.chalE2T.sep >>= fun _ => pure s) v1ScB = some (.ret sc1) := by
      rw [Lvm6.Whir.chalE2T_toChal]; exact hsc1V
    have hre3 : ∀ (K : List E2 → VerifierProgram Bool),
        (Lvm6.Whir.readFs Lvm6.Whir.chalE2T.toChalIface 518 >>= fun s =>
          Lvm6.Whir.chalE2T.sep >>= fun _ => K s) =
        ((Lvm6.Whir.readFs Lvm6.Whir.chalE2T.toChalIface 518 >>= fun s =>
          Lvm6.Whir.chalE2T.sep >>= fun _ => pure s) >>= K) := fun K => by
      simp only [hbindA, pure_bind]
    show afterV (Lvm6.Whir.readFs Lvm6.Whir.chalE2T.toChalIface 518 >>= fun s =>
        Lvm6.Whir.chalE2T.sep >>= fun _ => _) _ = _
    rw [hre3, afterV_bind_append _ hScB2, afterV_bind_append _ hqv1V, ← hps1Eq,
      show Ladder.lastStd.i = 1 from rfl,
      afterV_bind_append _ (Lvm6.Inner4Ary.Node.afterV_query 1 _ rows1)]
    rw [ite_eq_left (show ∀ k : Fin Ladder.lastStd.Fv.t, _ from hcond)]
    exact hsumV
  simpa only [List.append_assoc] using hStep1
end Trial.Entry.Child76.Refine
