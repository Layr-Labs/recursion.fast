import G3C24TailAssemble
import G3C24HeaderInputs
import G3C24Driver
import G3C24Commit
import G3C24NodeLink
import G3R24Closure

set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 1600000

namespace Lvm6.Node.T24

open RecursionFast Lvm Lvm.Replay Lvm6.Q Lvm6.QK Lvm6.Node Lvm6.Node.Split24
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V LeanVM.Parameters
open Lvm6.V.T24 (treeProgS24 treeColsOut24 Inst24 shV24)
open Lvm6.V.T24N
open Lvm6.Ty

theorem treeProgS24_local (x : Hdr) :
    treeProgS24 P17T24 x = R9T24.treeProg24 18 >>= fun out => pure (treeColsOut24 18 x.h out) := by
  unfold treeProgS24
  rw [ite_eq_left (by decide)]
  rfl

theorem spongePhase24_local : spongePhase24 P17T24 = SP.spongeBodyP placement24 := by
  unfold spongePhase24
  rw [ite_eq_left ⟨by decide, rfl⟩]

variable {M : Mem}

theorem tree_afterV24 {x : Hdr} {P : R9T24.TreeOut24 → Prop}
    (h : Runs M (layItems (R9T24.treeItems24 18) aTree24) (R9T24.treeProg24 18) P)
    (hp : PowLay M (layItems (R9T24.treeItems24 18) aTree24)) {vt : List V.Val} (hn : NoRows vt)
    (he : EvMatch M (layItems (R9T24.treeItems24 18) aTree24) (vt.map toEv)) :
    ∃ t, afterV (treeProgS24 P17T24 x) vt = some (.ret t) ∧ ∃ o, P o ∧ t = treeColsOut24 18 x.h o := by
  have hR : Runs M (layItems (R9T24.treeItems24 18) aTree24 ++ []) (treeProgS24 P17T24 x)
      fun t ↦ ∃ o, P o ∧ t = treeColsOut24 18 x.h o := by
    rw [treeProgS24_local]
    exact runs_bind h fun o ho ↦ runs_pure ⟨o, ho, rfl⟩
  rw [List.append_nil] at hR
  exact afterV_of_runs hR hp hn he

theorem sponge_afterV24 {P : K.SpOut → Prop} {Q : SP.LinkOut → Prop}
    (hs : Runs M (layItems (spItems 13) aSp24) (K.spCaller6 13) P)
    (hl : Runs M (layItems (linkItems 13) aLink24) (ksLinkProgE2 13 10 (rowsBK2 lkB 7567 8032)) Q)
    (hp : PowLay M (layItems (spItems 13 ++ linkItems 13) aSp24)) {vs : List V.Val} (hn : NoRows vs)
    (he : EvMatch M (layItems (spItems 13 ++ linkItems 13) aSp24) (vs.map toEv)) :
    ∃ s, afterV (spongePhase24 P17T24) vs = some (.ret s) ∧ ∃ o lk, P o ∧ Q lk ∧ s = SP.spSP placement24 o lk := by
  have hlay : layItems (spItems 13 ++ linkItems 13) aSp24 =
      layItems (spItems 13) aSp24 ++ (layItems (linkItems 13) aLink24 ++ []) := by
    rw [layItems_append, List.append_nil]
    rfl
  have hR : Runs M (layItems (spItems 13 ++ linkItems 13) aSp24) (spongePhase24 P17T24)
      fun s ↦ ∃ o lk, P o ∧ Q lk ∧ s = SP.spSP placement24 o lk := by
    rw [spongePhase24_local, SP.spongeBodyP, hlay, contRowsP24_eq]
    exact runs_bind hs fun o ho ↦ runs_bind hl fun lk hlk ↦ runs_pure ⟨o, lk, ho, hlk, rfl⟩
  exact afterV_of_runs hR hp hn he

theorem typed_afterV24 {Ti : TInst6} {pw : ℕ → FK} {acc : List E2 × E2} {L : Lvm.M3.Lay} {P : Lvm6.Ty.OpenClaimsE → Prop} {lay : List LEv}
    (hL : L = Lvm6.Ty.L6) (h : Runs M lay (Lvm6.Ty.typedProgE Ti L pw acc) P) (hp : PowLay M lay)
    {vy : List V.Val} (hn : NoRows vy) (he : EvMatch M lay (vy.map toEv)) :
    ∃ ty, afterV (typedPhase24 P17T24 Ti pw acc) vy = some (.ret ty) ∧ ∃ o, P o ∧ ty = Lvm6.Ty.claimsOnStackAt 14 o := by
  subst hL
  have hR : Runs M (lay ++ []) (typedPhase24 P17T24 Ti pw acc) fun ty ↦ ∃ o, P o ∧ ty = Lvm6.Ty.claimsOnStackAt 14 o := by
    rw [typedPhase24, ite_eq_left (by decide)]
    exact runs_bind h fun o ho ↦ runs_pure ⟨o, ho, rfl⟩
  rw [List.append_nil] at hR
  exact afterV_of_runs hR hp hn he


theorem nodeDecision24_of_runs {inst : Inst24} {vk : Digest} {ws : List Word}
    (hw : hashedLen6 P6T24 ≤ 8 * ws.length)
    (hM : ∀ j < ws.length, M.k j = Lvm.QLink.laneK ws j) (hpow : PowLanes6 P6T24 ws)
    {Pt : R9T24.TreeOut24 → Prop} {Ps : K.SpOut → Prop} {Pl : SP.LinkOut → Prop}
    {Py : OpenClaimsE → Prop}
    (hT : Runs M (layItems (R9T24.treeItems24 18) aTree24) (R9T24.treeProg24 18) Pt)
    (hS : Runs M (layItems (spItems 13) aSp24) (K.spCaller6 13) Ps)
    (hK : Runs M (layItems (linkItems 13) aLink24) (ksLinkProgE2 13 10 (rowsBK2 lkB 7567 8032)) Pl)
    (hY : let x := nodeHdr24 (reassemble6 P6T24 (decode6 P6T24 ws))
      Runs M (layItems (QD.tyItems ++ QD.mbItems) aTy24) (typedProgE (inst x).1 L6 (inst x).2.1 (inst x).2.2) Py)
    (htail : let x := nodeHdr24 (reassemble6 P6T24 (decode6 P6T24 ws))
      ∀ c0, afterV (commit6 P17T24) (segC ws) = some (.ret c0) →
        ∀ ot os lk oy, Pt ot → Ps os → Pl lk → Py oy →
        let t := treeColsOut24 18 x.h ot
        let s := SP.spSP placement24 os lk
        let ty := claimsOnStackAt 14 oy
        [t.slices, s.slices].length + (stackedOf c0 t s ty).length ≤ P17T24.J₀ ∧
        ∃ cl, afterV (ringPhase24 P17T24 [t.slices, s.slices] (stackedOf c0 t s ty)) (segR ws) = some (.ret cl) ∧
          afterV (Whir.whirP cl) (segO ws) = some (.ret true)) :
    let π := reassemble6 P6T24 (decode6 P6T24 ws)
    V.replay (prog6 (phases24 inst) P17T24 vk ((Lvm.Replay.bl π).take (V.hdrLen shV24)))
      ((accOf24 ws).map (V.NV.val π)).reverse = true := by
  dsimp only
  rw [split_acc]
  obtain ⟨⟨pT, nT, eT⟩, ⟨pS, nS, eS⟩, ⟨pY, nY, eY⟩, _⟩ := split24 hw hM hpow
  obtain ⟨c0, hc⟩ := hc24 hw hM hpow
  obtain ⟨t, ht, ot, hot, rfl⟩ := tree_afterV24 hT pT nT eT
  obtain ⟨s, hs, os, lk, hos, hlk, rfl⟩ := sponge_afterV24 hS hK pS nS eS
  obtain ⟨ty, hy, oy, hoy, rfl⟩ := typed_afterV24 rfl hY pY nY eY
  obtain ⟨hJ, cl, hr, hW⟩ := htail c0 hc ot os lk oy hot hos hlk hoy
  exact replay_prog6 (phases24 inst) P17T24 vk _ hc ht hs hy hJ hr hW

#print axioms nodeDecision24_of_runs

end Lvm6.Node.T24
