import Rate3PhiCorrection
import Lvm6VPhiLeafDiagData
import Lvm6VPhi2L
import PairLeafPlainData0
import PairLeafEvenData0
import PairLeafEvenData1
import PairLeafEvenData2
import PairLeafOddData0
import PairLeafOddData1

namespace Lvm6.V
open Lvm Lvm.E2V Lvm.Typed Lvm.Loop

def phiPlainTableLeaf : PT :=
  let packed := hexToBytes (String.join [pairLeafPlainHex0])
  match expandRate3Block packed 905421 with
  | some table => PT.ofLines (phbLines table) 2
  | none => PT.ofClsF #[] #[] 0

def phiEvenTableLeaf : PT :=
  let packed := hexToBytes (String.join [pairLeafEvenHex0, pairLeafEvenHex1, pairLeafEvenHex2])
  match expandRate3Block packed 2128062 with
  | some table => PT.ofLines (phbLines table) 0
  | none => PT.ofClsF #[] #[] 0

def phiOddTableLeaf : PT :=
  let packed := hexToBytes (String.join [pairLeafOddHex0, pairLeafOddHex1])
  match expandRate3Block packed 1261404 with
  | some table => PT.ofLines (phbLines table) 0
  | none => PT.ofClsF #[] #[] 0

def phiEvenLeaf : GK := phiEvenTableLeaf.gk.getD 0 default
def phiOddLeaf : GK := phiOddTableLeaf.gk.getD 0 default
def phiPairLeaf : PT := pairedTable phiPlainTableLeaf phiEvenLeaf phiOddLeaf

def phiDiagEntriesLeaf : List Q4 := diagGroupsLeaf.flatMap DiagGroup.ents

def phiPLeaf : PT := addPhiEntries phiPairLeaf phiDiagEntriesLeaf

def pairedOkLeaf : Bool := twinOK false phiEvenLeaf && twinOK true phiOddLeaf

def phiPlainNoGKLeaf : PT := { phiPlainTableLeaf with gk := #[] }
def phiPlainGKLeaf : GK := phiPlainTableLeaf.gk.getD 0 default
def plainPlan2LLeaf : GK2L := buildGK2L phiPlainGKLeaf
def evenPlan2LLeaf : GK2L := buildGK2L phiEvenLeaf
def phiOdd1Leaf : GK := shiftGKCols1 phiOddLeaf
def oddPlan2LLeaf : GK2L := buildGK2L phiOddLeaf
def odd1Plan2LLeaf : GK2L := buildGK2L phiOdd1Leaf

def fast2LOkLeaf : Bool :=
  pairedOkLeaf && phiPlainTableLeaf.okB && (phiPlainTableLeaf.gk.size == 1) && (phiPlainGKLeaf.l == 11) &&
    gk2lOk phiPlainGKLeaf plainPlan2LLeaf && gk2lOk phiEvenLeaf evenPlan2LLeaf &&
    gkColsInBounds phiOddLeaf && gk2lOk phiOddLeaf oddPlan2LLeaf && gk2lOk phiOdd1Leaf odd1Plan2LLeaf

def phiDiagValueLeaf (pt : List Lvm.FE2) : Lvm.FE2 :=
  let a := pt.take 2
  let m := (pt.drop 2).take 20
  let b := pt.drop 22
  let mh := kerF (m.drop 11)
  let bh := kerF (b.drop 11)
  (diagGroupsLeaf.map fun g => g.val (eqAtF a) m b mh bh).sum

theorem diagGroupsLeaf_bounds (g : DiagGroup) (h : g ∈ diagGroupsLeaf) : g.log ≤ 20 := by
  simp only [diagGroupsLeaf, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> decide

theorem phiDiagValueLeaf_eq (pt : List Lvm.FE2) (hlen : pt.length = 43) :
    phiDiagValueLeaf pt =
      (phiDiagEntriesLeaf.map (qv (eqAtF (pt.take 2)) (eqAtF ((pt.drop 2).take 20)) (eqAtF (pt.drop 22)))).sum := by
  unfold phiDiagValueLeaf phiDiagEntriesLeaf
  rw [sum_map_flatMap]
  refine congrArg List.sum (List.map_congr_left fun g hg => ?_)
  have hk := diagGroupsLeaf_bounds g hg
  apply DiagGroup.val_eq <;> simp [hlen] <;> omega

def phiFastLeaf (pt : List Lvm.FE2) : Lvm.FE2 :=
  if pt.length == 43 && fast2LOkLeaf then
    evalPaired2L phiPlainNoGKLeaf phiPlainGKLeaf plainPlan2LLeaf phiEvenLeaf evenPlan2LLeaf
      phiOddLeaf phiOdd1Leaf oddPlan2LLeaf odd1Plan2LLeaf diagGroupsLeaf pt
  else if pt.length == 43 && pairedOkLeaf then
    evalPaired phiPlainTableLeaf phiEvenLeaf phiOddLeaf pt + phiDiagValueLeaf pt
  else phiPLeaf.eval8 pt

theorem phiFastLeaf_eq : phiFastLeaf = phiPLeaf.eval := by
  funext pt
  unfold phiFastLeaf
  split
  · rename_i h
    simp only [fast2LOkLeaf, pairedOkLeaf, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hlen, ⟨⟨⟨⟨⟨⟨⟨⟨hEvOk, hOdOk⟩, hPok⟩, hPgk⟩, hPgl⟩, hP2L⟩, hEv2L⟩, hOdCb⟩, hOd2L⟩, hOd12L⟩ := h
    rw [phiPlainNoGKLeaf, phiPlainGKLeaf, phiOdd1Leaf,
      evalPaired2L_eq phiPlainTableLeaf plainPlan2LLeaf phiEvenLeaf evenPlan2LLeaf phiOddLeaf oddPlan2LLeaf odd1Plan2LLeaf diagGroupsLeaf pt
      hlen hPok hPgk hPgl hP2L hEvOk hEv2L hOdOk hOdCb hOd2L hOd12L,
      evalPaired_eq _ _ _ hEvOk hOdOk,
      show (diagGroupsLeaf.map fun g => g.val (eqAtF (pt.take 2)) ((pt.drop 2).take 20) (pt.drop 22)
        (kerF (((pt.drop 2).take 20).drop 11)) (kerF ((pt.drop 22).drop 11))).sum = phiDiagValueLeaf pt from rfl,
      phiDiagValueLeaf_eq _ hlen]
    simpa only [PT.eval8_eq, phiPLeaf, phiPairLeaf] using
      (eval8_addPhi phiPairLeaf phiDiagEntriesLeaf pt hlen).symm
  · split
    · rename_i _ h
      have hp : pt.length = 43 ∧ twinOK false phiEvenLeaf = true ∧ twinOK true phiOddLeaf = true := by
        simpa [pairedOkLeaf] using h
      rw [evalPaired_eq _ _ _ hp.2.1 hp.2.2, phiDiagValueLeaf_eq _ hp.1]
      simpa only [PT.eval8_eq, phiPLeaf, phiPairLeaf] using
        (eval8_addPhi phiPairLeaf phiDiagEntriesLeaf pt hp.1).symm
    · exact PT.eval8_eq _ _

/-- **Single-pass `γ`-weighted `Φ_{Q_leaf}` evaluator**: computes
`Φ_{Q_leaf}([0,0]++rxy) + γ·Φ_{Q_leaf}([1,0]++rxy) + γ²·(Φ_{Q_leaf}([0,1]++rxy) + Φ_{Q_leaf}([1,1]++rxy))`
in ONE unchanged `evalPaired2LFa` pass using `at4 = #[1, γ, γ², γ²]`. -/
def phiFastLeafG (γ : Lvm.FE2) (rxy : List Lvm.FE2) : Lvm.FE2 :=
  if rxy.length == 41 && fast2LOkLeaf then
    let g2 := mulE γ γ
    let at4 : Array Lvm.FE2 := #[1, γ, g2, g2]
    evalPaired2LFa phiPlainNoGKLeaf phiPlainGKLeaf plainPlan2LLeaf phiEvenLeaf evenPlan2LLeaf
      phiOddLeaf phiOdd1Leaf oddPlan2LLeaf odd1Plan2LLeaf diagGroupsLeaf
      (fun o => if h : o < 4 then at4[o] else at4.getD (o % 4) 0) rxy
  else
    phiFastLeaf ([0, 0] ++ rxy) + γ * phiFastLeaf ([1, 0] ++ rxy) +
      (γ * γ) * (phiFastLeaf ([0, 1] ++ rxy) + phiFastLeaf ([1, 1] ++ rxy))

private theorem faG_linLeaf (γ : Lvm.FE2) (o : ℕ) :
    (let at4 : Array Lvm.FE2 := #[1, γ, γ * γ, γ * γ]
     if h : o < 4 then at4[o] else at4.getD (o % 4) 0) =
      1 * eqAtF ([0, 0] : List Lvm.FE2) o + γ * eqAtF ([1, 0] : List Lvm.FE2) o +
      (γ * γ) * eqAtF ([0, 1] : List Lvm.FE2) o + (γ * γ) * eqAtF ([1, 1] : List Lvm.FE2) o := by
  have hmod : o % 4 < 4 := Nat.mod_lt o (by decide)
  have heq : ∀ (a0 a1 : Lvm.FE2), eqAtF [a0, a1] o = eqAtF [a0, a1] (o % 4) := fun a0 a1 => by
    simpa using eqAtF_mod [a0, a1] o
  rw [heq 0 0, heq 1 0, heq 0 1, heq 1 1]
  have hlhs : (let at4 : Array Lvm.FE2 := #[1, γ, γ * γ, γ * γ]
      if h : o < 4 then at4[o] else at4.getD (o % 4) 0) =
      (#[1, γ, γ * γ, γ * γ] : Array Lvm.FE2).getD (o % 4) 0 := by
    dsimp only
    split_ifs with h
    · rw [Nat.mod_eq_of_lt h]; simp [Array.getD, h]
    · rfl
  rw [hlhs]
  have h2 : (1 : Lvm.FE2) + 1 = 0 := by decide
  set r := o % 4
  interval_cases r <;> simp [eqAtF_succ, eqAtF_nil, h2]

theorem phiFastLeafG_eq (γ : Lvm.FE2) (rxy : List Lvm.FE2) :
    phiFastLeafG γ rxy =
      phiFastLeaf ([0, 0] ++ rxy) + γ * phiFastLeaf ([1, 0] ++ rxy) +
        (γ * γ) * (phiFastLeaf ([0, 1] ++ rxy) + phiFastLeaf ([1, 1] ++ rxy)) := by
  unfold phiFastLeafG
  split
  · rename_i h
    simp only [fast2LOkLeaf, pairedOkLeaf, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hlen, ⟨⟨⟨⟨⟨⟨⟨⟨hEvOk, hOdOk⟩, hPok⟩, hPgk⟩, hPgl⟩, hP2L⟩, hEv2L⟩, hOdCb⟩, hOd2L⟩, hOd12L⟩ := h
    have hm2 : mulE γ γ = γ * γ := mulE_eq γ γ
    simp only [hm2]
    have hfast : ∀ a0 a1 : Lvm.FE2,
        phiFastLeaf ([a0, a1] ++ rxy) =
          (phiPlainTableLeaf.ents.map (qv (eqAtF [a0, a1]) (eqAtF (rxy.take 20)) (eqAtF (rxy.drop 20)))).sum +
          ((phiEvenLeaf.ents.flatMap (expandTwins false)).map (qv (eqAtF [a0, a1]) (eqAtF (rxy.take 20)) (eqAtF (rxy.drop 20)))).sum +
          ((phiOddLeaf.ents.flatMap (expandTwins true)).map (qv (eqAtF [a0, a1]) (eqAtF (rxy.take 20)) (eqAtF (rxy.drop 20)))).sum +
          ((diagGroupsLeaf.flatMap DiagGroup.ents).map (qv (eqAtF [a0, a1]) (eqAtF (rxy.take 20)) (eqAtF (rxy.drop 20)))).sum := by
      intro a0 a1
      have hlen43 : ([a0, a1] ++ rxy).length = 43 := by simp [hlen]
      have hcond : (([a0, a1] ++ rxy).length == 43 && fast2LOkLeaf) = true := by
        simp [fast2LOkLeaf, pairedOkLeaf, hEvOk, hOdOk, hPok, hPgk, hPgl, hP2L, hEv2L, hOdCb, hOd2L, hOd12L, hlen]
      unfold phiFastLeaf
      rw [ite_eq_left hcond, phiPlainNoGKLeaf, phiPlainGKLeaf, phiOdd1Leaf,
        evalPaired2L_eq phiPlainTableLeaf plainPlan2LLeaf phiEvenLeaf evenPlan2LLeaf phiOddLeaf oddPlan2LLeaf odd1Plan2LLeaf diagGroupsLeaf
          ([a0, a1] ++ rxy) hlen43 hPok hPgk hPgl hP2L hEvOk hEv2L hOdOk hOdCb hOd2L hOd12L]
      have hdiag := phiDiagValueLeaf_eq ([a0, a1] ++ rxy) hlen43
      unfold evalPaired
      rw [ite_eq_left hlen43]
      dsimp only
      have ht2 : ([a0, a1] ++ rxy).take 2 = [a0, a1] := rfl
      have hd2 : ([a0, a1] ++ rxy).drop 2 = rxy := rfl
      have hd22 : ([a0, a1] ++ rxy).drop 22 = rxy.drop 20 := by
        rw [show (22 : ℕ) = 2 + 20 from rfl, ← List.drop_drop, hd2]
      have hP8 : phiPlainTableLeaf.eval8 ([a0, a1] ++ rxy) =
          (phiPlainTableLeaf.ents.map (qv (eqAtF (([a0, a1] ++ rxy).take 2))
            (eqAtF ((([a0, a1] ++ rxy).drop 2).take 20)) (eqAtF (([a0, a1] ++ rxy).drop 22)))).sum := by
        rw [PT.eval8_eq]
        unfold PT.eval
        rw [ite_eq_left hlen43]; dsimp only
        exact evalW_eq phiPlainTableLeaf hPok ([a0, a1] ++ rxy) hlen43 _ _ _ _
          (fun o => by split <;> simp)
          (fun x => by rw [SEq.atI_eq, mkSEqF_eq, mkSEq_at])
          (fun c => by rw [SEq.atI_eq, mkSEqF_eq, mkSEq_at])
          (fun y => by rw [SEq.atI_eq, mkSEqF_eq, mkSEq_at])
          _ _ _ _ _ rfl
          (by show kerF ((([a0, a1] ++ rxy).drop 22).tail.take 11) = kerF ((([a0, a1] ++ rxy).drop 22).take 12).tail
              cases ([a0, a1] ++ rxy).drop 22 <;> simp)
          rfl rfl rfl
      rw [hP8, ht2, hd2, hd22]
      have hm20 : (rxy.take 20).length = 20 := by simp [hlen]
      have hb21 : (rxy.drop 20).length = 21 := by simp [hlen]
      have hfc : cubeAt [a0, a1] (kerF [a0, a1]) = eqAtF [a0, a1] := funext (cubeAt_ker _)
      rw [hfc, evalTwin_eq false phiEvenLeaf hEvOk _ _ _ hm20 hb21,
        evalTwin_eq true phiOddLeaf hOdOk _ _ _ hm20 hb21]
      have hdg' : (diagGroupsLeaf.map fun g => g.val (eqAtF [a0, a1]) (rxy.take 20) (rxy.drop 20)
            (kerF ((rxy.take 20).drop 11)) (kerF ((rxy.drop 20).drop 11))).sum =
          ((diagGroupsLeaf.flatMap DiagGroup.ents).map (qv (eqAtF [a0, a1]) (eqAtF (rxy.take 20)) (eqAtF (rxy.drop 20)))).sum := by
        simpa only [phiDiagValueLeaf, phiDiagEntriesLeaf, ht2, hd2, hd22] using hdiag
      rw [hdg']
    rw [phiPlainNoGKLeaf, phiPlainGKLeaf, phiOdd1Leaf,
      evalPaired2LFa_eq_sum phiPlainTableLeaf plainPlan2LLeaf phiEvenLeaf evenPlan2LLeaf phiOddLeaf oddPlan2LLeaf odd1Plan2LLeaf diagGroupsLeaf _ rxy
        hlen hPok hPgk hPgl hP2L hEvOk hEv2L hOdOk hOdCb hOd2L hOd12L diagGroupsLeaf_bounds]
    rw [hfast 0 0, hfast 1 0, hfast 0 1, hfast 1 1]
    have h1 := qv_sum_lin4 phiPlainTableLeaf.ents (eqAtF (rxy.take 20)) (eqAtF (rxy.drop 20))
      1 γ (γ * γ) (γ * γ) _ _ _ _ _ (faG_linLeaf γ)
    have h2 := qv_sum_lin4 (phiEvenLeaf.ents.flatMap (expandTwins false)) (eqAtF (rxy.take 20)) (eqAtF (rxy.drop 20))
      1 γ (γ * γ) (γ * γ) _ _ _ _ _ (faG_linLeaf γ)
    have h3 := qv_sum_lin4 (phiOddLeaf.ents.flatMap (expandTwins true)) (eqAtF (rxy.take 20)) (eqAtF (rxy.drop 20))
      1 γ (γ * γ) (γ * γ) _ _ _ _ _ (faG_linLeaf γ)
    have h4 := qv_sum_lin4 (diagGroupsLeaf.flatMap DiagGroup.ents) (eqAtF (rxy.take 20)) (eqAtF (rxy.drop 20))
      1 γ (γ * γ) (γ * γ) _ _ _ _ _ (faG_linLeaf γ)
    rw [h1, h2, h3, h4]
    ring
  · rfl

end Lvm6.V
