import G3C24ChildHdr
import G3C24TailAssemble
import Lvm6NodeFinH

set_option autoImplicit false
set_option maxRecDepth 7000

namespace Lvm6.Node.T24

open RecursionFast LeanVM.Parameters Lvm Lvm.Loop Lvm6.Q Lvm6.Node.Hdr
open Lvm6.V.T24 (shV24)

theorem phiVars24 : P17T24.phiVars = 43 := rfl

theorem tyIn_hdr24 (Ti : Ty.TInst6) {M : Mem} {ws : List Word} {c : Digest}
    (hL : LinkOk6 P6T24 c (decode6 P6T24 ws)) (hm : (Lvm6.Q.hdrOf6 (decode6 P6T24 ws)).take 8 = Lvm6.Q.magic6)
    (hs : ∀ j < 2 ^ Dep.lay6.m, M.k (Dep.lay6.sb + j) = QLink.laneK ws j) (hz : M.k Dep.zC = 0) :
    TyIn M Ti (nodeHdr24 (reassemble6 P6T24 (decode6 P6T24 ws))) := by
  set H := Lvm6.Q.hdrOf6 (decode6 P6T24 ws) with hH
  have hlen : H.length = 824 := hdrOf6_length24 hL
  have hx : nodeHdr24 (reassemble6 P6T24 (decode6 P6T24 ws)) = hdrView P17T24 H := by
    obtain ⟨rest, hr⟩ := bl_reassemble24 (decode6 P6T24 ws)
    show hdrView P17T24 ((Lvm.Replay.bl (reassemble6 P6T24 (decode6 P6T24 ws))).take (V.hdrLen shV24)) = _
    rw [hr, show V.hdrLen shV24 = H.length by rw [hlen]; rfl, List.take_left]
  have hcell : ∀ l, l < 103 → M.k (Dep.sbC + Dep.hdrW l) = QSig.w64 (le8 H (8 * l)).toUInt64 := by
    intro l hl
    have hk : 32 + 8 * l + 8 ≤ (P6T24.getD 1 default).len := by
      rw [P6T24_get1]
      simp only [seedLen, hdrLen, phiVars24]
      omega
    have hj : Dep.hdrW l < 2 ^ Dep.lay6.m := by
      simp only [Dep.hdrW, Dep.lay6]
      omega
    rw [show Dep.sbC + Dep.hdrW l = Dep.lay6.sb + Dep.hdrW l from rfl, hs _ hj, laneK_w64, hdrW_eq,
      le8_hdr (P := P6T24) (ws := ws) (by rw [P6T24_get0]) P6T24_two hk]
  have hl8 : H.length = hdrLen P17T24 := by rw [hlen, hdrLen24]
  have hm' : H.take 8 = V.magic6 := hm
  rw [hx]
  refine ⟨?_, ?_⟩
  · have e := pwOf_of_cells P17T24 Ti H hl8 hm' (fun l ↦ if l < 103 then M.k (Dep.sbC + Dep.hdrW l) else M.k Dep.zC)
      (fun l hl ↦ by
        rw [hdrLen24] at hl
        simp only [show l < 103 by omega, ite_true]
        exact hcell l (by omega))
      (fun l hl ↦ by
        rw [hdrLen24] at hl
        simp only [show ¬ l < 103 by omega, ite_false, hz])
    rw [← e]
    funext y
    have hb : QD.pubBase (Dep.tiOf Ti.lay) = QD.pubBase Ti := rfl
    simp only [Dep.pubCOf, hb]
    by_cases h : y - QD.pubBase Ti < 103 <;> simp only [h, ite_true, ite_false] <;> rfl
  · have hv : (hdrView P17T24 H).accIn.1.length = Ty.phiVarsE := by
      simp only [hdrView, List.length_map, List.length_range, phiVars24]
      decide
    rw [accFix_eq _ hv, ← accIn_of_cells P17T24 H M (Dep.sbC + Dep.hdrW 0) (fun l h1 h2 ↦ by
      rw [← hdrW_add]
      exact hcell l (by simp only [hdrAccW, phiVars24] at h2; omega))]
    simp only [Dep.ainC, Dep.yInC, List.map_map, Function.comp_def, phiVars24]
    refine Prod.ext ?_ ?_
    · show List.map _ _ = List.map _ _
      apply List.map_congr_left
      intro i _
      rw [hdrW_add]
      rfl
    · show QK.ev2 M (Q2.ld2 (Dep.sbC + Dep.hdrW (15 + 86))) = _
      rw [hdrW_add]
      rfl

theorem rootLanes_hdr24 {M : Mem} {ws : List Word} {c : Digest} (hL : LinkOk6 P6T24 c (decode6 P6T24 ws))
    (hs : ∀ j < 2 ^ Dep.lay6.m, M.k (Dep.lay6.sb + j) = QLink.laneK ws j) :
    Fin.RootLanes M (nodeHdr24 (reassemble6 P6T24 (decode6 P6T24 ws))).h := by
  set H := Lvm6.Q.hdrOf6 (decode6 P6T24 ws) with hH
  have hlen : H.length = 824 := hdrOf6_length24 hL
  have hx : nodeHdr24 (reassemble6 P6T24 (decode6 P6T24 ws)) = hdrView P17T24 H := by
    obtain ⟨rest, hr⟩ := bl_reassemble24 (decode6 P6T24 ws)
    show hdrView P17T24 ((Lvm.Replay.bl (reassemble6 P6T24 (decode6 P6T24 ws))).take (V.hdrLen shV24)) = _
    rw [hr, show V.hdrLen shV24 = H.length by rw [hlen]; rfl, List.take_left]
  have hcell : ∀ l, l < 103 → M.k (Dep.sbC + Dep.hdrW l) = QSig.w64 (le8 H (8 * l)).toUInt64 := by
    intro l hl
    have hk : 32 + 8 * l + 8 ≤ (P6T24.getD 1 default).len := by
      rw [P6T24_get1]
      simp only [seedLen, hdrLen, phiVars24]
      omega
    have hj : Dep.hdrW l < 2 ^ Dep.lay6.m := by
      simp only [Dep.hdrW, Dep.lay6]
      omega
    rw [show Dep.sbC + Dep.hdrW l = Dep.lay6.sb + Dep.hdrW l from rfl, hs _ hj, laneK_w64, hdrW_eq,
      le8_hdr (P := P6T24) (ws := ws) (by rw [P6T24_get0]) P6T24_two hk]
  intro m hm
  rw [hx, Dep.hdrLaneC_eq]
  show K.ofLane (dLane (rdD H 24) m) = FK.toBF64 (M.k (Dep.sbC + Dep.hdrW (3 + m)))
  rw [hcell (3 + m) (by omega)]
  show K.ofLane (dLane (rdD H 24) m) = K.ofLane (K.lane (FK.toBF64 (QSig.w64 (le8 H (8 * (3 + m))).toUInt64)))
  rw [lane_toBF64]
  congr 1
  refine word_ext fun k hk ↦ ?_
  rw [byteOf_dLane _ _ hk, byteOf_le8 _ _ hk]
  have h32 : 8 * m + k < 32 := by omega
  simp only [rdD, Lvm.FS.dg, Vector.toArray_ofFn, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, h32,
    dite_true, Option.getD_some, getD_drop']
  congr 1
  omega


#print axioms tyIn_hdr24
#print axioms rootLanes_hdr24

end Lvm6.Node.T24
