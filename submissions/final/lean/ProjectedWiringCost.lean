import ProjectedSwitchRig
import ProjectedFilterStage

-- ProjectedSwitchPrice.lean
section
namespace ProjectedRow.Fold
open RecursionFast Lvm.X Lvm6.X Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk
open Quad.Tasks Quad.Tasks.Inner Quad.Tasks.Inner.Physical
open SuffixCheckBridge.Matrix SuffixCheckBridge.Matrix.X
open Lvm6
open ProjectedSwitch (First Second)
open Lvm (FE2)
open LeanVM.Parameters (E2)
open ProjectedRun (Terms)
open Delivery Recode
open Lvm6.Hybrid
open ProjectedRow.Collect (length)
open ProjectedOuterRecovery
open Physical.Machine
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000
attribute [local irreducible] rd semXIR runPrims scalar
variable {j:Side} {p m:ℕ} {f:Terms p m} {s:St} {M N:Mem}
def unmodified:Dense.Op→Bool
  | .worker => false
  | .load d _ => decide (d≠255)
  | .store .. => true
  | .block ps => ps.all fun p => decide (p.dst≠255)
  | .seq a b | .branch _ a b => unmodified a && unmodified b
  | .repeatK c _ _ a => decide (c≠255) && unmodified a
theorem unmodified_spec (op:Dense.Op) (h:unmodified op) : ¬Writes op.ir 255:=by
  induction op with
  | worker => contradiction
  | load d a => simp [unmodified] at h; exact Ne.symm h
  | store a b => change ¬ (255=cTmp); decide
  | block ps =>
    simp only [unmodified,List.all_eq_true,decide_eq_true_eq] at h
    exact fun ⟨p,hp,he⟩ => h p hp he
  | seq a b ha hb | branch _ a b ha hb =>
    simp only [unmodified,Bool.and_eq_true] at h
    exact not_or.mpr ⟨ha h.1,hb h.2⟩
  | repeatK c n k a ha =>
    simp only [unmodified,Bool.and_eq_true,decide_eq_true_eq] at h
    exact not_or.mpr ⟨Ne.symm h.1,not_or.mpr ⟨by decide,ha h.2⟩⟩
-- Summarize the destination checks and length compositionally. Each product
-- writes to the same registers regardless of its operands.
private def Stamp (ps:List Prim) (n:ℕ) : Prop :=
  ps.length=n ∧ ps.all (fun p => Dense.Op.available p.dst)=true ∧
    ps.all (fun p => decide (p.dst≠255))=true
private theorem Stamp.join {ps qs:List Prim} {a b:ℕ} (h:Stamp ps a) (k:Stamp qs b) :
    Stamp (ps++qs) (a+b) := by
  rw [Stamp,List.length_append,List.all_append,List.all_append,h.1,k.1,h.2.1,k.2.1,h.2.2,k.2.2]
  exact ⟨rfl,rfl,rfl⟩
private theorem stampRoll {n:ℕ} (v:Fin n→Product) : Stamp (roll n v) (2+n*37) := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    rw [roll,Nat.succ_mul,←Nat.add_assoc]
    exact (ih (fun i => v i.castSucc)).join (show Stamp (v (Fin.last n)).code 37 from ⟨rfl,rfl,rfl⟩)
private theorem stampPair {d:ℕ} (a b:ℕ) (hd:4≤d) (hu:d+2≤200) :
    Stamp (pairAdd d a b) 2 := by
  simp only [Stamp,pairAdd,List.length_cons,List.length_nil,List.all_cons,List.all_nil,
    Dense.Op.available,Bool.and_eq_true,decide_eq_true_eq]
  simp +decide [Prim.dst]
  omega
-- A copy takes two instructions. A sum runs the products and copies the result.
private theorem stampSeries {b d n:ℕ} (v:Fin n→Line b) (hd:4≤d) (hu:d+2*n≤200) :
    Stamp (series d n v) (List.ofFn (fun i => match v i with
      | .copy _ => 2 | .sum _ => 2+b*37+2)).sum := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    rw [series,List.ofFn_succ',List.concat_eq_append,List.sum_append,List.sum_singleton]
    apply Stamp.join (ih (fun i => v i.castSucc) (by omega))
    cases v (Fin.last n) with
    | copy a => exact stampPair _ _ (by omega) (by omega)
    | sum u => exact (stampRoll u).join (stampPair _ _ (by omega) (by omega))
private theorem stampGrow {b:ℕ} (j:Step) (g:Grid b) (u d:ℕ) (hd:4≤d) (hu:d+2*(b*2)≤200) :
    Stamp (grow j g u d) (List.ofFn (fun i => match build j g u i with
      | .copy _ => 2 | .sum _ => 2+b*37+2)).sum :=
  stampSeries (d:=d) (build j g u) hd hu
private theorem Stamp.count {ps:List Prim} {m n:ℕ} (h:Stamp ps m) (e:m=n) : Stamp ps n :=
  e ▸ h
private theorem stampC (j:Step) : Stamp (grow j gridC 36 40) 160 :=
  (stampGrow j gridC 36 40 (by decide) (by decide)).count (by cases j <;> decide +kernel)
private theorem stampB (j:Step) : Stamp (grow j gridB 40 48) 616 :=
  (stampGrow j gridB 40 48 (by decide) (by decide)).count (by cases j <;> decide +kernel)
private theorem stampA (j:Step) : Stamp (grow j gridA 48 64) 2416 :=
  (stampGrow j gridA 48 64 (by decide) (by decide)).count (by cases j <;> decide +kernel)
private theorem stampWeights (j:Step) : Stamp (prepareWeights j) 3198 := by
  have h : Stamp (initCode j) 6 := ⟨rfl,rfl,rfl⟩
  exact ((h.join (stampC j)).join (stampB j)).join (stampA j)
private theorem stampCombine : Stamp combine 596 :=
  (stampRoll inner).join (show Stamp (pairAdd 144 24 32) 2 from ⟨rfl,rfl,rfl⟩)
private theorem stampTable (g:Word→Word) (d a n:ℕ) (hd:4≤d) (hu:d<200) :
    Stamp (Lut.partials g d a n) (1+n*6) := by
  induction n with
  | zero =>
    simp only [Stamp,Lut.partials,List.length_cons,List.length_nil,List.all_cons,List.all_nil,
      Dense.Op.available,Bool.and_eq_true,decide_eq_true_eq]
    simp +decide [Prim.dst]
    omega
  | succ n ih =>
    rw [Lut.partials,Nat.succ_mul,←Nat.add_assoc]
    apply ih.join
    simp only [Stamp,Lut.bit,List.length_cons,List.length_nil,List.all_cons,List.all_nil,
      Dense.Op.available,Bool.and_eq_true,decide_eq_true_eq]
    simp +decide [Prim.dst]
    omega
private theorem stampLut : Stamp (Lut.limb 148 144 ++ Lut.limb 150 145) 1540 :=
  ((stampTable (Lut.component 0) 148 144 64 (by decide) (by decide)).join
    (stampTable (Lut.component 1) 149 144 64 (by decide) (by decide))).join
  ((stampTable (Lut.component 0) 150 145 64 (by decide) (by decide)).join
    (stampTable (Lut.component 1) 151 145 64 (by decide) (by decide)))
theorem counter (j:Side) : ¬ Writes (program j).ir 255:=by
  apply unmodified_spec
  have h := (stampWeights (step j)).2.2
  cases j <;>
    simp only [program,body,separate,unmodified,h,stampCombine.2.2,stampLut.2.2] <;>
    decide +kernel
private theorem checked {p:Dense.Op} {f k:Nat}
    (h:p.check 200=true ∧ p.fuel=f ∧ p.size=k) : Fixed p.ir f 0 k :=
  h.2.1 ▸ h.2.2 ▸ Dense.Op.valid h.1
theorem outer_fixed:Fixed (program .first).ir 18790488330 0 10894 := by
  apply checked (p:=program .first)
  simp only [program,body,separate,Dense.Op.check,Dense.Op.fuel,Dense.Op.size,
    (stampWeights (step .first)).1,(stampWeights (step .first)).2.1,
    stampCombine.1,stampCombine.2.1,stampLut.1,stampLut.2.1]
  decide +kernel
theorem middle_fixed:Fixed (program .middle).ir 2973767946 0 7830 := by
  apply checked (p:=program .middle)
  simp only [program,body,separate,Dense.Op.check,Dense.Op.fuel,Dense.Op.size,
    (stampWeights (step .middle)).1,(stampWeights (step .middle)).2.1,stampCombine.1,stampCombine.2.1]
  decide +kernel

end
end ProjectedRow.Fold
end

-- ProjectedWiringCost.lean
section
namespace Lvm6.ProjectedWorker.Core
open RecursionFast Lvm.X Lvm6.Hybrid.Decoder
open ProjectedRow ProjectedRow.Delivery
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
noncomputable section
def solveMiddle:XIR :=
  .seq (Fold.program .middle).ir (.seq (Recode.stage .middle) (Delivery.middle midMap))
def solveOuter:XIR :=
  .seq (Fold.program .first).ir (.seq (Recode.stage .first) (Delivery.outer bigMap))
theorem middle_fixed:Fixed solveMiddle 3002440770093 0 57206:=by
  have h:=Fold.middle_fixed.seq (Recode.stage_middle.seq (Delivery.middle_cost midMap))
  rw [show (Recode.Gather.program .middle).fuel=1149239310 by decide +kernel,
      show (Recode.Gather.program .middle).size=564 by decide +kernel] at h
  exact h
theorem outer_fixed:Fixed solveOuter 228037366577605 0 129593:=by
  have h:=Fold.outer_fixed.seq (Recode.stage_first.seq (Delivery.outer_cost bigMap))
  rw [show (Recode.Gather.program .first).fuel=8732540942 by decide +kernel,
      show (Recode.Gather.program .first).size=2100 by decide +kernel] at h
  exact h
end
end Lvm6.ProjectedWorker.Core
end
