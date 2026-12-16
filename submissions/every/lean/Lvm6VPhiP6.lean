import Rate3PhiCorrection
import Lvm6VPhiDiagData
import PairPlainData0
import PairPlainData1
import PairPlainData2
import PairPlainData3
import PairPlainData4
import PairPlainData5
import PairPlainData6
import PairPlainData7
import PairPlainData8
import PairPlainData9
import PairPlainData10
import PairPlainData11
import PairPlainData12
import PairPlainData13
import PairPlainData14
import PairPlainData15
import PairPlainData16
import PairEvenData0
import PairEvenData1
import PairEvenData2
import PairOddData0

namespace Lvm6.V
open Lvm Lvm.E2V Lvm.Typed Lvm.Loop

def phiPlainTable6 : PT :=
  let packed := hexToBytes (String.join [pairPlainHex0, pairPlainHex1, pairPlainHex2, pairPlainHex3, pairPlainHex4, pairPlainHex5, pairPlainHex6, pairPlainHex7, pairPlainHex8, pairPlainHex9, pairPlainHex10, pairPlainHex11, pairPlainHex12, pairPlainHex13, pairPlainHex14, pairPlainHex15, pairPlainHex16])
  match expandRate3Block packed 7980087 with
  | some table => PT.ofLines (phbLines table) 2
  | none => PT.ofClsF #[] #[] 0

def phiEvenTable6 : PT :=
  let packed := hexToBytes (String.join [pairEvenHex0, pairEvenHex1, pairEvenHex2])
  match expandRate3Block packed 1565076 with
  | some table => PT.ofLines (phbLines table) 0
  | none => PT.ofClsF #[] #[] 0

def phiOddTable6 : PT :=
  let packed := hexToBytes (String.join [pairOddHex0])
  match expandRate3Block packed 158018 with
  | some table => PT.ofLines (phbLines table) 0
  | none => PT.ofClsF #[] #[] 0

def phiEven6 : GK := phiEvenTable6.gk.getD 0 default
def phiOdd6 : GK := phiOddTable6.gk.getD 0 default
def phiPair6 : PT := pairedTable phiPlainTable6 phiEven6 phiOdd6

def phiDiagEntries6 : List Q4 := diagGroups6.flatMap DiagGroup.ents

def phiP6 : PT := addPhiEntries phiPair6 phiDiagEntries6

def pairedOk6 : Bool := twinOK false phiEven6 && twinOK true phiOdd6

def phiDiagValue6 (pt : List Lvm.FE2) : Lvm.FE2 :=
  let a := pt.take 2
  let m := (pt.drop 2).take 20
  let b := pt.drop 22
  let mh := kerF (m.drop 11)
  let bh := kerF (b.drop 11)
  (diagGroups6.map fun g => g.val (eqAtF a) m b mh bh).sum

theorem diagGroups6_bounds (g : DiagGroup) (h : g ∈ diagGroups6) : g.log ≤ 20 := by
  simp only [diagGroups6, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> decide

theorem phiDiagValue6_eq (pt : List Lvm.FE2) (hlen : pt.length = 43) :
    phiDiagValue6 pt =
      (phiDiagEntries6.map (qv (eqAtF (pt.take 2)) (eqAtF ((pt.drop 2).take 20)) (eqAtF (pt.drop 22)))).sum := by
  unfold phiDiagValue6 phiDiagEntries6
  rw [sum_map_flatMap]
  refine congrArg List.sum (List.map_congr_left fun g hg => ?_)
  have hk := diagGroups6_bounds g hg
  apply DiagGroup.val_eq <;> simp [hlen] <;> omega

def phiFast6 (pt : List Lvm.FE2) : Lvm.FE2 :=
  if pt.length == 43 && pairedOk6 then
    evalPaired phiPlainTable6 phiEven6 phiOdd6 pt + phiDiagValue6 pt
  else phiP6.eval8 pt

theorem phiFast6_eq : phiFast6 = phiP6.eval := by
  funext pt
  unfold phiFast6
  split
  · rename_i h
    have hp : pt.length = 43 ∧ twinOK false phiEven6 = true ∧ twinOK true phiOdd6 = true := by
      simpa [pairedOk6] using h
    rw [evalPaired_eq _ _ _ hp.2.1 hp.2.2, phiDiagValue6_eq _ hp.1]
    simpa only [PT.eval8_eq, phiP6, phiPair6] using
      (eval8_addPhi phiPair6 phiDiagEntries6 pt hp.1).symm
  · exact PT.eval8_eq _ _

end Lvm6.V
