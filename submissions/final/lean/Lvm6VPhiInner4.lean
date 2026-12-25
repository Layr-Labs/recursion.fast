-- Deployed 2-level `(7+4) x (6+5)` checked structural interning `Phi_Q` evaluators for BOTH
-- rescued `Static-449` `Leaf4` (`b = 0`, `M = 21`, `ht = [22, 20]`, `q = [27, 20]`, `gQ = [21, 20]`) and
-- `Pure4` (`b = 2`, `M = 21`, `κs = 12`, `ht = [22, 20]`, `q = [27, 20]`, `gQ = [21, 20]`),
-- backed by LZ4-HC compressed PHB 1 `CLASSES + LOOPS + SRUNS + Paired Even/Odd` tables (`~8.4 MiB` hex, `~3.96 MiB` LZ4).
import Rate3PhiCorrection
import Lvm6VPhi2L
import PairInner4LeafPlainData0
import PairInner4LeafPlainData1
import PairInner4LeafPlainData2
import PairInner4LeafEvenData0
import PairInner4LeafEvenData1
import PairInner4PurePlainData0
import PairInner4PurePlainData1
import PairInner4PureEvenData0
import PairInner4PureEvenData1
import PairInner4OddData0

set_option autoImplicit false

namespace Lvm6.V

open Lvm Lvm.E2V Lvm.Typed Lvm.Loop

/-! ## 1. Shared helper lemma for `γ`-weighted 4-matrix `at4 = #[1, γ, γ², γ²]` -/

private theorem faG_linInner4 (γ : Lvm.FE2) (o : ℕ) :
    (let at4 : Array Lvm.FE2 := #[1, γ, γ * γ, γ * γ]
     if h : o < 4 then at4[o] else at4.getD (o % 4) 0) =
      1 * eqAtF ([0, 0] : List Lvm.FE2) o + γ * eqAtF ([1, 0] : List Lvm.FE2) o +
      (γ * γ) * eqAtF ([0, 1] : List Lvm.FE2) o + (γ * γ) * eqAtF ([1, 1] : List Lvm.FE2) o := by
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
  have hmod : o % 4 < 4 := Nat.mod_lt o (by decide)
  set r := o % 4
  interval_cases r <;> simp [eqAtF_succ, eqAtF_nil, h2]

/-! ## 2. Rescued `Static-449` `Leaf4` (`b = 0`) `Phi_Q` table and fast 2-level evaluators -/

def phiPlainTableLeaf4 : PT :=
  let packed := hexToBytes (String.join [pairInner4LeafPlainHex0, pairInner4LeafPlainHex1, pairInner4LeafPlainHex2])
  match expandRate3Block packed 2617545 with
  | some table => PT.ofLines (phbLines table) 2
  | none => PT.ofClsF #[] #[] 0

def phiEvenTableLeaf4 : PT :=
  let packed := hexToBytes (String.join [pairInner4LeafEvenHex0, pairInner4LeafEvenHex1])
  match expandRate3Block packed 1877475 with
  | some table => PT.ofLines (phbLines table) 0
  | none => PT.ofClsF #[] #[] 0

def phiOddTableLeaf4 : PT :=
  let packed := hexToBytes pairInner4LeafOddHex0
  match expandRate3Block packed 241830 with
  | some table => PT.ofLines (phbLines table) 0
  | none => PT.ofClsF #[] #[] 0

def phiEvenLeaf4 : GK := phiEvenTableLeaf4.gk.getD 0 default
def phiOddLeaf4  : GK := phiOddTableLeaf4.gk.getD 0 default
def phiPLeaf4    : PT := pairedTable phiPlainTableLeaf4 phiEvenLeaf4 phiOddLeaf4

def pairedOkLeaf4 : Bool := twinOK false phiEvenLeaf4 && twinOK true phiOddLeaf4

def phiPlainNoGKLeaf4 : PT   := { phiPlainTableLeaf4 with gk := #[] }
def phiPlainGKLeaf4   : GK   := phiPlainTableLeaf4.gk.getD 0 default
def plainPlan2LLeaf4  : GK2L := buildGK2L phiPlainGKLeaf4
def evenPlan2LLeaf4   : GK2L := buildGK2L phiEvenLeaf4

def fast2LOkLeaf4 : Bool :=
  pairedOkLeaf4 && phiPlainTableLeaf4.okB && (phiPlainTableLeaf4.gk.size == 1) && (phiPlainGKLeaf4.l == 11) &&
    gk2lOk phiPlainGKLeaf4 plainPlan2LLeaf4 && gk2lOk phiEvenLeaf4 evenPlan2LLeaf4

/-- Precomputed deduplicated kernel-table index lists for `phiPlainNoGKLeaf4` (`-31%` `V_inner` speedup). -/
def ksPlainNoGKLeaf4 : PTKs := PT.ksOf phiPlainNoGKLeaf4

def phiFastLeaf4 (pt : List Lvm.FE2) : Lvm.FE2 :=
  if pt.length == 43 && fast2LOkLeaf4 then
    evalPaired2LSharedWithKs phiPlainNoGKLeaf4 phiPlainGKLeaf4 plainPlan2LLeaf4
      phiEvenLeaf4 evenPlan2LLeaf4 phiOddLeaf4 [] ksPlainNoGKLeaf4 pt
  else if pt.length == 43 && pairedOkLeaf4 then
    evalPaired phiPlainTableLeaf4 phiEvenLeaf4 phiOddLeaf4 pt
  else phiPLeaf4.eval8 pt

theorem phiFastLeaf4_eq : phiFastLeaf4 = phiPLeaf4.eval := by
  funext pt
  unfold phiFastLeaf4
  split
  · rename_i h
    simp only [fast2LOkLeaf4, pairedOkLeaf4, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hlen, ⟨⟨⟨⟨⟨hEvOk, hOdOk⟩, hPok⟩, hPgk⟩, hPgl⟩, hP2L⟩, hEv2L⟩ := h
    rw [phiPlainNoGKLeaf4, phiPlainGKLeaf4,
      evalPaired2LSharedWithKs_eq phiPlainTableLeaf4 plainPlan2LLeaf4 phiEvenLeaf4 evenPlan2LLeaf4 phiOddLeaf4 [] ksPlainNoGKLeaf4 pt
        hlen hPok hPgk hPgl hP2L hEvOk hEv2L hOdOk (fun _ h => by simp at h),
      evalPaired_eq _ _ _ hEvOk hOdOk]
    simp [phiPLeaf4]
  · split
    · rename_i _ h
      have hp : pt.length = 43 ∧ twinOK false phiEvenLeaf4 = true ∧ twinOK true phiOddLeaf4 = true := by
        simpa [pairedOkLeaf4] using h
      rw [evalPaired_eq _ _ _ hp.2.1 hp.2.2]
      rfl
    · exact PT.eval8_eq _ _

def phiFastLeaf4G (γ : Lvm.FE2) (rxy : List Lvm.FE2) : Lvm.FE2 :=
  if rxy.length == 41 && fast2LOkLeaf4 then
    let g2 := mulE γ γ
    let at4 : Array Lvm.FE2 := #[1, γ, g2, g2]
    evalPaired2LFaSharedWithKs phiPlainNoGKLeaf4 phiPlainGKLeaf4 plainPlan2LLeaf4
      phiEvenLeaf4 evenPlan2LLeaf4 phiOddLeaf4 [] ksPlainNoGKLeaf4
      (fun o => if h : o < 4 then at4[o] else at4.getD (o % 4) 0) rxy
  else
    phiFastLeaf4 ([0, 0] ++ rxy) + γ * phiFastLeaf4 ([1, 0] ++ rxy) +
      (γ * γ) * (phiFastLeaf4 ([0, 1] ++ rxy) + phiFastLeaf4 ([1, 1] ++ rxy))

theorem phiFastLeaf4G_eq (γ : Lvm.FE2) (rxy : List Lvm.FE2) :
    phiFastLeaf4G γ rxy =
      phiFastLeaf4 ([0, 0] ++ rxy) + γ * phiFastLeaf4 ([1, 0] ++ rxy) +
        (γ * γ) * (phiFastLeaf4 ([0, 1] ++ rxy) + phiFastLeaf4 ([1, 1] ++ rxy)) := by
  unfold phiFastLeaf4G
  split
  · rename_i h
    simp only [fast2LOkLeaf4, pairedOkLeaf4, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hlen, ⟨⟨⟨⟨⟨hEvOk, hOdOk⟩, hPok⟩, hPgk⟩, hPgl⟩, hP2L⟩, hEv2L⟩ := h
    have hm2 : mulE γ γ = γ * γ := mulE_eq γ γ
    simp only [hm2]
    have hfast : ∀ a0 a1 : Lvm.FE2,
        phiFastLeaf4 ([a0, a1] ++ rxy) =
          (phiPlainTableLeaf4.ents.map (qv (eqAtF [a0, a1]) (eqAtF (rxy.take 20)) (eqAtF (rxy.drop 20)))).sum +
          ((phiEvenLeaf4.ents.flatMap (expandTwins false)).map (qv (eqAtF [a0, a1]) (eqAtF (rxy.take 20)) (eqAtF (rxy.drop 20)))).sum +
          ((phiOddLeaf4.ents.flatMap (expandTwins true)).map (qv (eqAtF [a0, a1]) (eqAtF (rxy.take 20)) (eqAtF (rxy.drop 20)))).sum := by
      intro a0 a1
      have hlen43 : ([a0, a1] ++ rxy).length = 43 := by simp [hlen]
      have hcond : (([a0, a1] ++ rxy).length == 43 && fast2LOkLeaf4) = true := by
        simp [fast2LOkLeaf4, pairedOkLeaf4, hEvOk, hOdOk, hPok, hPgk, hPgl, hP2L, hEv2L, hlen]
      unfold phiFastLeaf4
      rw [ite_eq_left hcond, phiPlainNoGKLeaf4, phiPlainGKLeaf4,
        evalPaired2LSharedWithKs_eq phiPlainTableLeaf4 plainPlan2LLeaf4 phiEvenLeaf4 evenPlan2LLeaf4 phiOddLeaf4 [] ksPlainNoGKLeaf4
          ([a0, a1] ++ rxy) hlen43 hPok hPgk hPgl hP2L hEvOk hEv2L hOdOk (fun _ h => by simp at h)]
      unfold evalPaired
      rw [ite_eq_left hlen43]; dsimp only
      have ht2 : ([a0, a1] ++ rxy).take 2 = [a0, a1] := rfl
      have hd2 : ([a0, a1] ++ rxy).drop 2 = rxy := rfl
      have hd22 : ([a0, a1] ++ rxy).drop 22 = rxy.drop 20 := by
        rw [show (22 : ℕ) = 2 + 20 from rfl, ← List.drop_drop, hd2]
      have hP8 : phiPlainTableLeaf4.eval8 ([a0, a1] ++ rxy) =
          (phiPlainTableLeaf4.ents.map (qv (eqAtF (([a0, a1] ++ rxy).take 2))
            (eqAtF ((([a0, a1] ++ rxy).drop 2).take 20)) (eqAtF (([a0, a1] ++ rxy).drop 22)))).sum := by
        rw [PT.eval8_eq]; unfold PT.eval; rw [ite_eq_left hlen43]; dsimp only
        exact evalW_eq phiPlainTableLeaf4 hPok ([a0, a1] ++ rxy) hlen43 _ _ _ _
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
      rw [hfc, evalTwin_eq false phiEvenLeaf4 hEvOk _ _ _ hm20 hb21,
        evalTwin_eq true phiOddLeaf4 hOdOk _ _ _ hm20 hb21]
      simp
    rw [phiPlainNoGKLeaf4, phiPlainGKLeaf4,
      evalPaired2LFaSharedWithKs_eq_sum phiPlainTableLeaf4 plainPlan2LLeaf4 phiEvenLeaf4 evenPlan2LLeaf4 phiOddLeaf4 [] ksPlainNoGKLeaf4 _ rxy
        hlen hPok hPgk hPgl hP2L hEvOk hEv2L hOdOk (fun _ h => by simp at h)]
    rw [hfast 0 0, hfast 1 0, hfast 0 1, hfast 1 1]
    have h1 := qv_sum_lin4 phiPlainTableLeaf4.ents (eqAtF (rxy.take 20)) (eqAtF (rxy.drop 20))
      1 γ (γ * γ) (γ * γ) _ _ _ _ _ (faG_linInner4 γ)
    have h2 := qv_sum_lin4 (phiEvenLeaf4.ents.flatMap (expandTwins false)) (eqAtF (rxy.take 20)) (eqAtF (rxy.drop 20))
      1 γ (γ * γ) (γ * γ) _ _ _ _ _ (faG_linInner4 γ)
    have h3 := qv_sum_lin4 (phiOddLeaf4.ents.flatMap (expandTwins true)) (eqAtF (rxy.take 20)) (eqAtF (rxy.drop 20))
      1 γ (γ * γ) (γ * γ) _ _ _ _ _ (faG_linInner4 γ)
    simp only [List.flatMap_nil, List.map_nil, List.sum_nil, add_zero]
    rw [h1, h2, h3]; ring
  · rfl

/-! ## 3. Rescued `Static-449` 2-child `Pure4` (`b ∈ {1, 2}`, tree-free binary node) `Phi_Q` table and fast 2-level evaluators -/

def phiPlainTablePure4 : PT :=
  let packed := hexToBytes (String.join [pairInner4PurePlainHex0, pairInner4PurePlainHex1])
  match expandRate3Block packed 1678695 with
  | some table => PT.ofLines (phbLines table) 2
  | none => PT.ofClsF #[] #[] 0

def phiEvenTablePure4 : PT :=
  let packed := hexToBytes (String.join [pairInner4PureEvenHex0, pairInner4PureEvenHex1])
  match expandRate3Block packed 1370308 with
  | some table => PT.ofLines (phbLines table) 0
  | none => PT.ofClsF #[] #[] 0

def phiOddTablePure4 : PT :=
  let packed := hexToBytes pairInner4PureOddHex0
  match expandRate3Block packed 199854 with
  | some table => PT.ofLines (phbLines table) 0
  | none => PT.ofClsF #[] #[] 0

def phiEvenPure4 : GK := phiEvenTablePure4.gk.getD 0 default
def phiOddPure4  : GK := phiOddTablePure4.gk.getD 0 default
def phiPPure4    : PT := pairedTable phiPlainTablePure4 phiEvenPure4 phiOddPure4

def pairedOkPure4 : Bool := twinOK false phiEvenPure4 && twinOK true phiOddPure4

def phiPlainNoGKPure4 : PT   := { phiPlainTablePure4 with gk := #[] }
def phiPlainGKPure4   : GK   := phiPlainTablePure4.gk.getD 0 default
def plainPlan2LPure4  : GK2L := buildGK2L phiPlainGKPure4
def evenPlan2LPure4   : GK2L := buildGK2L phiEvenPure4

def fast2LOkPure4 : Bool :=
  pairedOkPure4 && phiPlainTablePure4.okB && (phiPlainTablePure4.gk.size == 1) && (phiPlainGKPure4.l == 11) &&
    gk2lOk phiPlainGKPure4 plainPlan2LPure4 && gk2lOk phiEvenPure4 evenPlan2LPure4

/-- Precomputed deduplicated kernel-table index lists for `phiPlainNoGKPure4` (`-31%` `V_inner` speedup). -/
def ksPlainNoGKPure4 : PTKs := PT.ksOf phiPlainNoGKPure4

def phiFastPure4 (pt : List Lvm.FE2) : Lvm.FE2 :=
  if pt.length == 43 && fast2LOkPure4 then
    evalPaired2LSharedWithKs phiPlainNoGKPure4 phiPlainGKPure4 plainPlan2LPure4
      phiEvenPure4 evenPlan2LPure4 phiOddPure4 [] ksPlainNoGKPure4 pt
  else if pt.length == 43 && pairedOkPure4 then
    evalPaired phiPlainTablePure4 phiEvenPure4 phiOddPure4 pt
  else phiPPure4.eval8 pt

theorem phiFastPure4_eq : phiFastPure4 = phiPPure4.eval := by
  funext pt
  unfold phiFastPure4
  split
  · rename_i h
    simp only [fast2LOkPure4, pairedOkPure4, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hlen, ⟨⟨⟨⟨⟨hEvOk, hOdOk⟩, hPok⟩, hPgk⟩, hPgl⟩, hP2L⟩, hEv2L⟩ := h
    rw [phiPlainNoGKPure4, phiPlainGKPure4,
      evalPaired2LSharedWithKs_eq phiPlainTablePure4 plainPlan2LPure4 phiEvenPure4 evenPlan2LPure4 phiOddPure4 [] ksPlainNoGKPure4 pt
        hlen hPok hPgk hPgl hP2L hEvOk hEv2L hOdOk (fun _ h => by simp at h),
      evalPaired_eq _ _ _ hEvOk hOdOk]
    simp [phiPPure4]
  · split
    · rename_i _ h
      have hp : pt.length = 43 ∧ twinOK false phiEvenPure4 = true ∧ twinOK true phiOddPure4 = true := by
        simpa [pairedOkPure4] using h
      rw [evalPaired_eq _ _ _ hp.2.1 hp.2.2]
      rfl
    · exact PT.eval8_eq _ _

def phiFastPure4G (γ : Lvm.FE2) (rxy : List Lvm.FE2) : Lvm.FE2 :=
  if rxy.length == 41 && fast2LOkPure4 then
    let g2 := mulE γ γ
    let at4 : Array Lvm.FE2 := #[1, γ, g2, g2]
    evalPaired2LFaSharedWithKs phiPlainNoGKPure4 phiPlainGKPure4 plainPlan2LPure4
      phiEvenPure4 evenPlan2LPure4 phiOddPure4 [] ksPlainNoGKPure4
      (fun o => if h : o < 4 then at4[o] else at4.getD (o % 4) 0) rxy
  else
    phiFastPure4 ([0, 0] ++ rxy) + γ * phiFastPure4 ([1, 0] ++ rxy) +
      (γ * γ) * (phiFastPure4 ([0, 1] ++ rxy) + phiFastPure4 ([1, 1] ++ rxy))

theorem phiFastPure4G_eq (γ : Lvm.FE2) (rxy : List Lvm.FE2) :
    phiFastPure4G γ rxy =
      phiFastPure4 ([0, 0] ++ rxy) + γ * phiFastPure4 ([1, 0] ++ rxy) +
        (γ * γ) * (phiFastPure4 ([0, 1] ++ rxy) + phiFastPure4 ([1, 1] ++ rxy)) := by
  unfold phiFastPure4G
  split
  · rename_i h
    simp only [fast2LOkPure4, pairedOkPure4, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hlen, ⟨⟨⟨⟨⟨hEvOk, hOdOk⟩, hPok⟩, hPgk⟩, hPgl⟩, hP2L⟩, hEv2L⟩ := h
    have hm2 : mulE γ γ = γ * γ := mulE_eq γ γ
    simp only [hm2]
    have hfast : ∀ a0 a1 : Lvm.FE2,
        phiFastPure4 ([a0, a1] ++ rxy) =
          (phiPlainTablePure4.ents.map (qv (eqAtF [a0, a1]) (eqAtF (rxy.take 20)) (eqAtF (rxy.drop 20)))).sum +
          ((phiEvenPure4.ents.flatMap (expandTwins false)).map (qv (eqAtF [a0, a1]) (eqAtF (rxy.take 20)) (eqAtF (rxy.drop 20)))).sum +
          ((phiOddPure4.ents.flatMap (expandTwins true)).map (qv (eqAtF [a0, a1]) (eqAtF (rxy.take 20)) (eqAtF (rxy.drop 20)))).sum := by
      intro a0 a1
      have hlen43 : ([a0, a1] ++ rxy).length = 43 := by simp [hlen]
      have hcond : (([a0, a1] ++ rxy).length == 43 && fast2LOkPure4) = true := by
        simp [fast2LOkPure4, pairedOkPure4, hEvOk, hOdOk, hPok, hPgk, hPgl, hP2L, hEv2L, hlen]
      unfold phiFastPure4
      rw [ite_eq_left hcond, phiPlainNoGKPure4, phiPlainGKPure4,
        evalPaired2LSharedWithKs_eq phiPlainTablePure4 plainPlan2LPure4 phiEvenPure4 evenPlan2LPure4 phiOddPure4 [] ksPlainNoGKPure4
          ([a0, a1] ++ rxy) hlen43 hPok hPgk hPgl hP2L hEvOk hEv2L hOdOk (fun _ h => by simp at h)]
      unfold evalPaired
      rw [ite_eq_left hlen43]; dsimp only
      have ht2 : ([a0, a1] ++ rxy).take 2 = [a0, a1] := rfl
      have hd2 : ([a0, a1] ++ rxy).drop 2 = rxy := rfl
      have hd22 : ([a0, a1] ++ rxy).drop 22 = rxy.drop 20 := by
        rw [show (22 : ℕ) = 2 + 20 from rfl, ← List.drop_drop, hd2]
      have hP8 : phiPlainTablePure4.eval8 ([a0, a1] ++ rxy) =
          (phiPlainTablePure4.ents.map (qv (eqAtF (([a0, a1] ++ rxy).take 2))
            (eqAtF ((([a0, a1] ++ rxy).drop 2).take 20)) (eqAtF (([a0, a1] ++ rxy).drop 22)))).sum := by
        rw [PT.eval8_eq]; unfold PT.eval; rw [ite_eq_left hlen43]; dsimp only
        exact evalW_eq phiPlainTablePure4 hPok ([a0, a1] ++ rxy) hlen43 _ _ _ _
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
      rw [hfc, evalTwin_eq false phiEvenPure4 hEvOk _ _ _ hm20 hb21,
        evalTwin_eq true phiOddPure4 hOdOk _ _ _ hm20 hb21]
      simp
    rw [phiPlainNoGKPure4, phiPlainGKPure4,
      evalPaired2LFaSharedWithKs_eq_sum phiPlainTablePure4 plainPlan2LPure4 phiEvenPure4 evenPlan2LPure4 phiOddPure4 [] ksPlainNoGKPure4 _ rxy
        hlen hPok hPgk hPgl hP2L hEvOk hEv2L hOdOk (fun _ h => by simp at h)]
    rw [hfast 0 0, hfast 1 0, hfast 0 1, hfast 1 1]
    have h1 := qv_sum_lin4 phiPlainTablePure4.ents (eqAtF (rxy.take 20)) (eqAtF (rxy.drop 20))
      1 γ (γ * γ) (γ * γ) _ _ _ _ _ (faG_linInner4 γ)
    have h2 := qv_sum_lin4 (phiEvenPure4.ents.flatMap (expandTwins false)) (eqAtF (rxy.take 20)) (eqAtF (rxy.drop 20))
      1 γ (γ * γ) (γ * γ) _ _ _ _ _ (faG_linInner4 γ)
    have h3 := qv_sum_lin4 (phiOddPure4.ents.flatMap (expandTwins true)) (eqAtF (rxy.take 20)) (eqAtF (rxy.drop 20))
      1 γ (γ * γ) (γ * γ) _ _ _ _ _ (faG_linInner4 γ)
    simp only [List.flatMap_nil, List.map_nil, List.sum_nil, add_zero]
    rw [h1, h2, h3]; ring
  · rfl

/-! ## 4. Paired `Pure4 + Leaf4` evaluators (`phiFastInner4Pair`, `phiFastInner4PairG`) -/

/-- Merged `PTKs` index lists across `Pure4` and `Leaf4` (one `mkPTTabs` build per point). -/
def ksPlainNoGKBoth4 : PTKs := PTKs.merge ksPlainNoGKPure4 ksPlainNoGKLeaf4

/-- Precomputed O(N) reuse maps from `Pure4` `loPats` into `Leaf4` `loPats` (`Plain` 59.1%, `Even` 11.7%). -/
def plainReuse4 : Array ℕ := buildReuseMap plainPlan2LPure4.loPats plainPlan2LLeaf4.loPats
def evenReuse4  : Array ℕ := buildReuseMap evenPlan2LPure4.loPats evenPlan2LLeaf4.loPats

/-- Combined startup guard for `phiFastInner4Pair` and `phiFastInner4PairG`. -/
def pairFast2LOk4 : Bool :=
  fast2LOkPure4 && fast2LOkLeaf4 &&
    reuseMapOk plainPlan2LPure4.loPats plainPlan2LLeaf4.loPats plainReuse4 &&
    reuseMapOk evenPlan2LPure4.loPats evenPlan2LLeaf4.loPats evenReuse4

/-- Paired `Pure4 + Leaf4` evaluator sharing one `ctx`, one `tabs`, and `Plain`/`Even` `loVals`. -/
def phiFastInner4Pair (pt : List Lvm.FE2) : Lvm.FE2 × Lvm.FE2 :=
  if pt.length == 43 && pairFast2LOk4 then
    let a := pt.take 2
    let at4 := ((List.range 4).map fun o => eqAtF a o).toArray
    let fa : ℕ → Lvm.FE2 := fun o => if h : o < at4.size then at4[o] else eqAtF a o
    let ctx := mkPaired2LFaCtx (pt.drop 2)
    let tabs := mkPTTabs ksPlainNoGKBoth4 ctx.m ctx.b ctx.sm.lo ctx.st.lo ctx.sb.lo ctx.sm.hi ctx.sb.hi
    let loPlainPure := buildLoVals ctx.wLoPlain plainPlan2LPure4.loPats
    let loPlainLeaf := buildLoValsReuse ctx.wLoPlain plainPlan2LLeaf4.loPats plainReuse4 loPlainPure
    let loEvenPure := buildLoVals ctx.wLoEven evenPlan2LPure4.loPats
    let loEvenLeaf := buildLoValsReuse ctx.wLoEven evenPlan2LLeaf4.loPats evenReuse4 loEvenPure
    (evalPaired2LFaCtxSharedWithLoBothTabs phiPlainNoGKPure4 phiPlainGKPure4 plainPlan2LPure4
       phiEvenPure4 evenPlan2LPure4 phiOddPure4 [] fa ctx tabs loPlainPure loEvenPure,
     evalPaired2LFaCtxSharedWithLoBothTabs phiPlainNoGKLeaf4 phiPlainGKLeaf4 plainPlan2LLeaf4
       phiEvenLeaf4 evenPlan2LLeaf4 phiOddLeaf4 [] fa ctx tabs loPlainLeaf loEvenLeaf)
  else (phiFastPure4 pt, phiFastLeaf4 pt)

theorem phiFastInner4Pair_eq (pt : List Lvm.FE2) :
    phiFastInner4Pair pt = (phiFastPure4 pt, phiFastLeaf4 pt) := by
  unfold phiFastInner4Pair
  split
  · rename_i h
    simp only [pairFast2LOk4, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hlen, ⟨⟨hFastP, hFastL⟩, hRmPlain⟩, hRmEven⟩ := h
    have hPokP : phiPlainTablePure4.okB = true := by
      simp only [fast2LOkPure4, Bool.and_eq_true] at hFastP; exact hFastP.1.1.1.1.2
    have hPokL : phiPlainTableLeaf4.okB = true := by
      simp only [fast2LOkLeaf4, Bool.and_eq_true] at hFastL; exact hFastL.1.1.1.1.2
    have hNoGKP : phiPlainNoGKPure4.okB = true := by
      simp only [phiPlainNoGKPure4, PT.okB, PT.kok, Bool.and_eq_true] at hPokP ⊢
      exact ⟨hPokP.1, ⟨⟨⟨hPokP.2.1.1.1, hPokP.2.1.1.2⟩, by simp⟩, hPokP.2.2⟩⟩
    have hNoGKL : phiPlainNoGKLeaf4.okB = true := by
      simp only [phiPlainNoGKLeaf4, PT.okB, PT.kok, Bool.and_eq_true] at hPokL ⊢
      exact ⟨hPokL.1, ⟨⟨⟨hPokL.2.1.1.1, hPokL.2.1.1.2⟩, by simp⟩, hPokL.2.2⟩⟩
    have hlen41 : (pt.drop 2).length = 41 := by simp [hlen]
    have hcondP : (pt.length == 43 && fast2LOkPure4) = true := by simp [hlen, hFastP]
    have hcondL : (pt.length == 43 && fast2LOkLeaf4) = true := by simp [hlen, hFastL]
    dsimp only
    rw [buildLoVals_eq, buildLoVals_eq, buildLoValsReuse_eq _ _ _ _ hRmPlain, buildLoValsReuse_eq _ _ _ _ hRmEven]
    rw [evalPaired2LFaCtxSharedWithLoBothTabs_eq, evalPaired2LFaCtxSharedWithLoBothTabs_eq]
    rw [evalPaired2LFaCtxSharedWithLoTabs_eq _ hNoGKP ksPlainNoGKBoth4 _ _ _ _ _ _ _ (pt.drop 2) hlen41]
    rw [evalPaired2LFaCtxSharedWithLoTabs_eq _ hNoGKL ksPlainNoGKBoth4 _ _ _ _ _ _ _ (pt.drop 2) hlen41]
    conv_rhs =>
      unfold phiFastPure4 phiFastLeaf4
      rw [ite_eq_left hcondP, ite_eq_left hcondL]
      unfold evalPaired2LSharedWithKs
      rw [evalPaired2LFaCtxSharedWithLoTabs_eq _ hNoGKP ksPlainNoGKPure4 _ _ _ _ _ _ _ (pt.drop 2) hlen41]
      rw [evalPaired2LFaCtxSharedWithLoTabs_eq _ hNoGKL ksPlainNoGKLeaf4 _ _ _ _ _ _ _ (pt.drop 2) hlen41]
  · rfl

/-- Paired `γ`-batched `Pure4 + Leaf4` evaluator sharing one `ctx`, one `tabs`, and `Plain`/`Even` `loVals`. -/
def phiFastInner4PairG (γ : Lvm.FE2) (rxy : List Lvm.FE2) : Lvm.FE2 × Lvm.FE2 :=
  if rxy.length == 41 && pairFast2LOk4 then
    let g2 := mulE γ γ
    let at4 : Array Lvm.FE2 := #[1, γ, g2, g2]
    let fa : ℕ → Lvm.FE2 := fun o => if h : o < 4 then at4[o] else at4.getD (o % 4) 0
    let ctx := mkPaired2LFaCtx rxy
    let tabs := mkPTTabs ksPlainNoGKBoth4 ctx.m ctx.b ctx.sm.lo ctx.st.lo ctx.sb.lo ctx.sm.hi ctx.sb.hi
    let loPlainPure := buildLoVals ctx.wLoPlain plainPlan2LPure4.loPats
    let loPlainLeaf := buildLoValsReuse ctx.wLoPlain plainPlan2LLeaf4.loPats plainReuse4 loPlainPure
    let loEvenPure := buildLoVals ctx.wLoEven evenPlan2LPure4.loPats
    let loEvenLeaf := buildLoValsReuse ctx.wLoEven evenPlan2LLeaf4.loPats evenReuse4 loEvenPure
    (evalPaired2LFaCtxSharedWithLoBothTabs phiPlainNoGKPure4 phiPlainGKPure4 plainPlan2LPure4
       phiEvenPure4 evenPlan2LPure4 phiOddPure4 [] fa ctx tabs loPlainPure loEvenPure,
     evalPaired2LFaCtxSharedWithLoBothTabs phiPlainNoGKLeaf4 phiPlainGKLeaf4 plainPlan2LLeaf4
       phiEvenLeaf4 evenPlan2LLeaf4 phiOddLeaf4 [] fa ctx tabs loPlainLeaf loEvenLeaf)
  else (phiFastPure4G γ rxy, phiFastLeaf4G γ rxy)

theorem phiFastInner4PairG_eq (γ : Lvm.FE2) (rxy : List Lvm.FE2) :
    phiFastInner4PairG γ rxy = (phiFastPure4G γ rxy, phiFastLeaf4G γ rxy) := by
  unfold phiFastInner4PairG
  split
  · rename_i h
    simp only [pairFast2LOk4, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hlen, ⟨⟨hFastP, hFastL⟩, hRmPlain⟩, hRmEven⟩ := h
    have hPokP : phiPlainTablePure4.okB = true := by
      simp only [fast2LOkPure4, Bool.and_eq_true] at hFastP; exact hFastP.1.1.1.1.2
    have hPokL : phiPlainTableLeaf4.okB = true := by
      simp only [fast2LOkLeaf4, Bool.and_eq_true] at hFastL; exact hFastL.1.1.1.1.2
    have hNoGKP : phiPlainNoGKPure4.okB = true := by
      simp only [phiPlainNoGKPure4, PT.okB, PT.kok, Bool.and_eq_true] at hPokP ⊢
      exact ⟨hPokP.1, ⟨⟨⟨hPokP.2.1.1.1, hPokP.2.1.1.2⟩, by simp⟩, hPokP.2.2⟩⟩
    have hNoGKL : phiPlainNoGKLeaf4.okB = true := by
      simp only [phiPlainNoGKLeaf4, PT.okB, PT.kok, Bool.and_eq_true] at hPokL ⊢
      exact ⟨hPokL.1, ⟨⟨⟨hPokL.2.1.1.1, hPokL.2.1.1.2⟩, by simp⟩, hPokL.2.2⟩⟩
    have hcondP : (rxy.length == 41 && fast2LOkPure4) = true := by simp [hlen, hFastP]
    have hcondL : (rxy.length == 41 && fast2LOkLeaf4) = true := by simp [hlen, hFastL]
    dsimp only
    rw [buildLoVals_eq, buildLoVals_eq, buildLoValsReuse_eq _ _ _ _ hRmPlain, buildLoValsReuse_eq _ _ _ _ hRmEven]
    rw [evalPaired2LFaCtxSharedWithLoBothTabs_eq, evalPaired2LFaCtxSharedWithLoBothTabs_eq]
    rw [evalPaired2LFaCtxSharedWithLoTabs_eq _ hNoGKP ksPlainNoGKBoth4 _ _ _ _ _ _ _ rxy hlen]
    rw [evalPaired2LFaCtxSharedWithLoTabs_eq _ hNoGKL ksPlainNoGKBoth4 _ _ _ _ _ _ _ rxy hlen]
    conv_rhs =>
      unfold phiFastPure4G phiFastLeaf4G
      rw [ite_eq_left hcondP, ite_eq_left hcondL]
      unfold evalPaired2LFaSharedWithKs
      rw [evalPaired2LFaCtxSharedWithLoTabs_eq _ hNoGKP ksPlainNoGKPure4 _ _ _ _ _ _ _ rxy hlen]
      rw [evalPaired2LFaCtxSharedWithLoTabs_eq _ hNoGKL ksPlainNoGKLeaf4 _ _ _ _ _ _ _ rxy hlen]
  · rfl

end Lvm6.V
