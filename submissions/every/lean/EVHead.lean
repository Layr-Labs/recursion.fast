import EVRootLanes

set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 1200000

namespace Lvm6.Node2.EV.CCHar

open RecursionFast Lvm Lvm.Replay Lvm6.Q Lvm6.QK Lvm6.Node Lvm6.Node.Dep
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V LeanVM.Parameters
open Lvm6.Node2.EV Lvm6.Node2.EV.OpenSlots Lvm6.Node2.EV.Row
open Lvm6.K.RideP.EV Lvm6.AsmFrob6 Lvm6.QC.Frob6 Lvm6.QC.L1PQ2 Lvm6.QC.PQ2
open Lvm6.Whir.PQ Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.TermP1 Lvm6.Whir.PQ.BLD Lvm6.Whir.PQ2Bridge
open Lvm6.PQ2Params17
open Multiproof.SmallCaps


open Lvm6.Node.Split Lvm6.QK.W
theorem commit_ret_ev (sh : Shape) (xB n x0 y : E) (f : ℕ → E)
    (hp : LeanVM.Protocol.Verifier.powOK (sh.lvl 0).gOod x0) :
    afterV (commit6 sh) ([.cap (sh.levs.getD 0 default).ht (sh.levs.getD 0 default).wd] ++
      ([.c xB] ++ ([.e n, .c x0] ++ (((List.range (sh.M - 1)).map f).map V.Val.c ++ [.e y])))) =
      some (.ret ((fun pt ↦ eqPt (e2OfE x0 :: ((List.range (sh.M - 1)).map f).map e2OfE) pt), e2OfE y)) := by
  have hcap : afterV (VerifierProgram.readCommitment (sh.levs.getD 0 default).ht (sh.levs.getD 0 default).wd)
      [.cap (sh.levs.getD 0 default).ht (sh.levs.getD 0 default).wd] = some (.ret ()) := by
    simp [afterV, VerifierProgram.readCommitment]
  have hsep : afterV e2Sep [.c xB] = some (.ret ()) := rfl
  have hgrp : afterV (grp6 (sh.lvl 0).gOod (sh.M - 1))
      ([.e n, .c x0] ++ ((List.range (sh.M - 1)).map f).map V.Val.c) =
      some (.ret (e2OfE x0 :: ((List.range (sh.M - 1)).map f).map e2OfE)) := by
    have e := afterV_drawN ((List.range (sh.M - 1)).map f)
      (fun cs ↦ (VerifierProgram.ret (e2OfE x0 :: cs.map e2OfE) : VerifierProgram (List E2)))
    rw [List.length_map, List.length_range] at e
    show afterV (if LeanVM.Protocol.Verifier.powOK (sh.lvl 0).gOod x0 then
      Lvm6.drawN (sh.M - 1) (fun cs ↦ VerifierProgram.ret (e2OfE x0 :: cs.map e2OfE)) else .fail)
        (((List.range (sh.M - 1)).map f).map V.Val.c) = _
    simp only [hp, ↓reduceIte]
    rw [e]; rfl
  have hread : afterV e2Read [.e y] = some (.ret (e2OfE y)) := rfl
  rw [show [V.Val.e n, .c x0] ++ (((List.range (sh.M - 1)).map f).map V.Val.c ++ [.e y]) =
    ([.e n, .c x0] ++ ((List.range (sh.M - 1)).map f).map V.Val.c) ++ ([.e y] ++ []) by simp]
  rw [commit6, afterV_bind_append _ hcap, afterV_bind_append _ hsep, afterV_bind_append _ hgrp,
    afterV_bind_append _ hread]
  rfl

theorem inpD_z0_y0_ev :
    Dep.inpD.z0 = (List.range P17.M).map (QC.ansAt (123 + 4 * 2 ^ 3 + 9)) ∧
    Dep.inpD.y0 = [ld2 (123 + 4 * 2 ^ 3 + 9 + 10 + 9 * (P17.M - 1))] ∧
    Dep.inpD.z0.all fixedC2 = true ∧ Dep.inpD.y0.all fixedC2 = true := by
  decide +kernel

end Lvm6.Node2.EV.CCHar
