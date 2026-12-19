-- New for every H(0) (Δ5 C4). The H(0) circuit's embedded class table `phiP6H` (the leader's `Lvm6VPhiP6`, removed in
-- the swap, over the exporter's H(0) data modules `Pair{Plain,Even,Odd}DataH*`; the leader's diagonal groups).
-- Additive: no existing definition changes. Joins and `expandRate3Block` sizes are the exporter's (`lz4pack.py p6
-- --suffix H`). Δ6 (cone edge e): it no longer imports the leader's `Lvm6VPhiP6`; `diagGroups6_bounds` now lives in
-- `Lvm6VPhiDiagData`.
import Rate3PhiCorrection
import Lvm6VPhiDiagData
import Lvm6VPhi2L
import PairPlainDataH0
import PairPlainDataH1
import PairPlainDataH2
import PairPlainDataH3
import PairPlainDataH4
import PairPlainDataH5
import PairPlainDataH6
import PairPlainDataH7
import PairPlainDataH8
import PairPlainDataH9
import PairPlainDataH10
import PairEvenDataH0
import PairEvenDataH1
import PairEvenDataH2
import PairEvenDataH3
import PairEvenDataH4
import PairEvenDataH5
import PairOddDataH0

/-!
# The H(0) class table (`phiP6H`, DESIGN-D5 §1.5)

The leader's construction (`Lvm6VPhiP6`, removed in the swap) over the exporter's H(0) Φ plan: the plain, even and odd
tables (`expandRate3Block` of the H(0) data: 4,283,679 / 3,173,382 / 384,057 bytes, against the leader's 4,318,602 /
3,380,790 / 404,426), paired, with the leader's diagonal groups `diagGroups6` (bounded by the leader's
`diagGroups6_bounds`). Nothing is proved about the data: the start-up guard checks the table against the H(0)
program (`phiChkG`). **`phiFast6H_eq : phiFast6H = phiP6H.eval`**, as `phiFast6_eq`.
-/

set_option autoImplicit false

namespace Lvm6.V
open Lvm Lvm.E2V Lvm.Typed Lvm.Loop

/-- The H(0) plain class table (the exporter's packed PHB lines, expanded). -/
def phiPlainTable6H : PT :=
  let packed := hexToBytes (String.join [pairPlainHexH0, pairPlainHexH1, pairPlainHexH2, pairPlainHexH3, pairPlainHexH4, pairPlainHexH5, pairPlainHexH6, pairPlainHexH7, pairPlainHexH8, pairPlainHexH9, pairPlainHexH10])
  match expandRate3Block packed 4283679 with
  | some table => PT.ofLines (phbLines table) 2
  | none => PT.ofClsF #[] #[] 0

/-- The H(0) even twin table. -/
def phiEvenTable6H : PT :=
  let packed := hexToBytes (String.join [pairEvenHexH0, pairEvenHexH1, pairEvenHexH2, pairEvenHexH3, pairEvenHexH4, pairEvenHexH5])
  match expandRate3Block packed 3173382 with
  | some table => PT.ofLines (phbLines table) 0
  | none => PT.ofClsF #[] #[] 0

/-- The H(0) odd twin table. -/
def phiOddTable6H : PT :=
  let packed := hexToBytes (String.join [pairOddHexH0])
  match expandRate3Block packed 384057 with
  | some table => PT.ofLines (phbLines table) 0
  | none => PT.ofClsF #[] #[] 0

/-- The H(0) even twin group. -/
def phiEven6H : GK := phiEvenTable6H.gk.getD 0 default
/-- The H(0) odd twin group. -/
def phiOdd6H : GK := phiOddTable6H.gk.getD 0 default
/-- The H(0) paired table (plain with its twins). -/
def phiPair6H : PT := pairedTable phiPlainTable6H phiEven6H phiOdd6H

/-- The diagonal entries (the leader's groups). -/
def phiDiagEntries6H : List Q4 := diagGroups6.flatMap DiagGroup.ents

/-- **The H(0) embedded class table**: the paired table with the diagonal entries. -/
def phiP6H : PT := addPhiEntries phiPair6H phiDiagEntries6H

/-- The twin groups are well formed. -/
def pairedOk6H : Bool := twinOK false phiEven6H && twinOK true phiOdd6H

/-- The plain table without its group. -/
def phiPlainNoGK6H : PT := { phiPlainTable6H with gk := #[] }
/-- The plain table's group. -/
def phiPlainGK6H : GK := phiPlainTable6H.gk.getD 0 default
/-- The plain group's two-level plan. -/
def plainPlan2L6H : GK2L := buildGK2L phiPlainGK6H
/-- The even group's two-level plan. -/
def evenPlan2L6H : GK2L := buildGK2L phiEven6H

/-- The two-level fast path's preconditions. -/
def fast2LOk6H : Bool :=
  pairedOk6H && phiPlainTable6H.okB && (phiPlainTable6H.gk.size == 1) && (phiPlainGK6H.l == 11) &&
    gk2lOk phiPlainGK6H plainPlan2L6H && gk2lOk phiEven6H evenPlan2L6H

/-- The diagonal groups' value at a point. -/
def phiDiagValue6H (pt : List Lvm.FE2) : Lvm.FE2 :=
  let a := pt.take 2
  let m := (pt.drop 2).take 20
  let b := pt.drop 22
  let mh := kerF (m.drop 11)
  let bh := kerF (b.drop 11)
  (diagGroups6.map fun g => g.val (eqAtF a) m b mh bh).sum

theorem phiDiagValue6H_eq (pt : List Lvm.FE2) (hlen : pt.length = 43) :
    phiDiagValue6H pt =
      (phiDiagEntries6H.map (qv (eqAtF (pt.take 2)) (eqAtF ((pt.drop 2).take 20)) (eqAtF (pt.drop 22)))).sum := by
  unfold phiDiagValue6H phiDiagEntries6H
  rw [sum_map_flatMap]
  refine congrArg List.sum (List.map_congr_left fun g hg => ?_)
  have hk := diagGroups6_bounds g hg
  apply DiagGroup.val_eq <;> simp [hlen] <;> omega

/-- **The H(0) table's fast evaluation** (two-level, paired, or plain; `phiFast6H_eq`). -/
def phiFast6H (pt : List Lvm.FE2) : Lvm.FE2 :=
  if pt.length == 43 && fast2LOk6H then
    evalPaired2L phiPlainNoGK6H phiPlainGK6H plainPlan2L6H phiEven6H evenPlan2L6H phiOdd6H diagGroups6 pt
  else if pt.length == 43 && pairedOk6H then
    evalPaired phiPlainTable6H phiEven6H phiOdd6H pt + phiDiagValue6H pt
  else phiP6H.eval8 pt

theorem phiFast6H_eq : phiFast6H = phiP6H.eval := by
  funext pt
  unfold phiFast6H
  split
  · rename_i h
    simp only [fast2LOk6H, pairedOk6H, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hlen, ⟨⟨⟨⟨⟨hEvOk, hOdOk⟩, hPok⟩, hPgk⟩, hPgl⟩, hP2L⟩, hEv2L⟩ := h
    rw [phiPlainNoGK6H, phiPlainGK6H,
      evalPaired2L_eq phiPlainTable6H plainPlan2L6H phiEven6H evenPlan2L6H phiOdd6H diagGroups6 pt
      hlen hPok hPgk hPgl hP2L hEvOk hEv2L,
      evalPaired_eq _ _ _ hEvOk hOdOk,
      show (diagGroups6.map fun g => g.val (eqAtF (pt.take 2)) ((pt.drop 2).take 20) (pt.drop 22)
        (kerF (((pt.drop 2).take 20).drop 11)) (kerF ((pt.drop 22).drop 11))).sum = phiDiagValue6H pt from rfl,
      phiDiagValue6H_eq _ hlen]
    simpa only [PT.eval8_eq, phiP6H, phiPair6H] using
      (eval8_addPhi phiPair6H phiDiagEntries6H pt hlen).symm
  · split
    · rename_i _ h
      have hp : pt.length = 43 ∧ twinOK false phiEven6H = true ∧ twinOK true phiOdd6H = true := by
        simpa [pairedOk6H] using h
      rw [evalPaired_eq _ _ _ hp.2.1 hp.2.2, phiDiagValue6H_eq _ hp.1]
      simpa only [PT.eval8_eq, phiP6H, phiPair6H] using
        (eval8_addPhi phiPair6H phiDiagEntries6H pt hp.1).symm
    · exact PT.eval8_eq _ _

end Lvm6.V
