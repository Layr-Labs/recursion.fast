import EVLift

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

theorem rootLanes_ev {M : Mem} {ws : List Word} {c : Digest}
    (hL : LinkOk6 P6 c (decode6 P6 ws))
    (hs : ∀ j < 114, M.k (Dep.lay6.sb + j) = QLink.laneK ws j) :
    RootLanesEV M (hdrOfV Multiproof.SmallCaps2.vS2 (reassemble6 P6 (decode6 P6 ws))).h := by
  have hhdr : hdrOfV Multiproof.SmallCaps2.vS2 (reassemble6 P6 (decode6 P6 ws)) =
      Lvm6.Node.hdrOf6 (reassemble6 P6 (decode6 P6 ws)) := by
    unfold hdrOfV Lvm6.Node.hdrOf6
    rw [show V.hdrLen Multiproof.SmallCaps2.vS2 = V.hdrLen (toV P17) by decide +kernel]
  rw [hhdr]
  set H := Lvm6.Q.hdrOf6 (decode6 P6 ws)
  have hlen : H.length = 824 := hdrOf6_length hL
  have hx : Lvm6.Node.hdrOf6 (reassemble6 P6 (decode6 P6 ws)) = hdrView P17 H := by
    obtain ⟨rest, hr⟩ := bl_reassemble (decode6 P6 ws)
    show hdrView P17 ((Lvm.Replay.bl (reassemble6 P6 (decode6 P6 ws))).take (V.hdrLen (toV P17))) = _
    rw [hr, show V.hdrLen (toV P17) = H.length by rw [hlen]; rfl, List.take_left]
  have hcell : ∀ l, l < 103 → M.k (Dep.sbC + Dep.hdrW l) = QSig.w64 (le8 H (8 * l)).toUInt64 := by
    intro l hl
    have hk : 32 + 8 * l + 8 ≤ (P6.getD 1 default).len := by
      rw [Lvm6.Node.P6_get1]
      simp only [seedLen, hdrLen, cdConsts_P17.1]; omega
    have hj : Dep.hdrW l < 114 := by simp only [Dep.hdrW]; omega
    rw [show Dep.sbC + Dep.hdrW l = Dep.lay6.sb + Dep.hdrW l from rfl, hs _ hj,
      Lvm6.Node.Hdr.laneK_w64, Lvm6.Node.Hdr.hdrW_eq,
      Lvm6.Q.le8_hdr (P := P6) (ws := ws) (by rw [Lvm6.Node.P6_get0]) Lvm6.Node.P6_two hk]
  intro m hm
  rw [hx, Dep.hdrLaneC_eq]
  show K.ofLane (dLane (rdD H 24) m) = FK.toBF64 (M.k (Dep.sbC + Dep.hdrW (3 + m)))
  rw [hcell (3 + m) (by omega)]
  show K.ofLane (dLane (rdD H 24) m) =
    K.ofLane (K.lane (FK.toBF64 (QSig.w64 (le8 H (8 * (3 + m))).toUInt64)))
  rw [Lvm6.Node.Hdr.lane_toBF64]
  congr 1
  refine Lvm6.word_ext fun k hk ↦ ?_
  rw [Lvm6.byteOf_dLane _ _ hk, Lvm6.Node.Hdr.byteOf_le8 _ _ hk]
  have h32 : 8 * m + k < 32 := by omega
  simp only [rdD, Lvm.FS.dg, Vector.toArray_ofFn, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn,
    h32, dite_true, Option.getD_some, Lvm6.Node.Hdr.getD_drop']
  congr 1; omega

end Lvm6.Node2.EV.CCHar
