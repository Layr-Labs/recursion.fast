import ProjectedSwitchMath
namespace ProjectedRow.Fold
open RecursionFast Lvm.X Lvm6.X Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk
open Quad.Tasks Quad.Tasks.Inner Quad.Tasks.Inner.Physical
open SuffixCheckBridge.Matrix SuffixCheckBridge.Matrix.X
open Lvm6
open ProjectedSwitch (First Second)
open Lvm (FE2)
open ProjectedMatrix ProjectedMatrix.Puncture
open LeanVM.Parameters (E2)
open ProjectedRun (Terms)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 8000
open Physical.Machine
variable {b d n i:ℕ} {M N:Mem}
def before (d i:ℕ):=32≤ i∧(i < d∨256≤ i)
def arg (d i:ℕ):=32≤ i∧(i+1 < d∨256≤ i)
def eqUntil (d:ℕ) (M N:Mem) := ∀ i,before d i→ rd N i=rd M i
theorem eqUntil.read (h:eqUntil d M N) (hi:arg d i) :
    readPair N i=readPair M i:=by
  unfold arg at hi
  rw [readPair,readPair,h i (by unfold before;omega),h (i+1) (by unfold before;omega)]
inductive Line (b:ℕ)
| copy (i:ℕ)
| sum (v:Fin b→Product)
def Line.code (j:ℕ):Line b→List Prim
| .copy i => pairAdd j i 32
| .sum v => roll b v ++ pairAdd j 24 32
def Line.legal (d:ℕ):Line b→Prop
| .copy i => arg d i
| .sum v => ∀ i,arg d (v i).left∧arg d (v i).right∧arg d (v i).base
def Line.eval (M:Mem):Line b→F
| .copy i => readPair M i
| .sum v => ∑ i,(v i).eval M
theorem Line.stable {l:Line b} (hl:l.legal d) (h:eqUntil d M N) :
    l.eval N=l.eval M:=by
  cases l with
  | copy i => exact h.read hl
  | sum v =>
    rw [eval,eval]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨ha,hb,hc⟩:=(show ∀ i,arg d (v i).left∧arg d (v i).right∧arg d (v i).base from hl) i
    rw [Product.eval,Product.eval,h.read ha,h.read hb,h.read hc]
theorem Line.run (l:Line b) (hl:l.legal d) {j:ℕ} (hd:36≤d)
    (hlo:d≤j) (hhi:j + 1 < 256) (h:Inv M) (h0:readPair M 32=0) :
    let N:=runPrims (l.code j) M
    Inv N∧(∀ i,before j i→ rd N i=rd M i)∧readPair N j=l.eval M:=by
  have hs:256≤M.size:=h.1
  cases l with
  | copy i =>
    change arg d i at hl
    unfold arg at hl
    simp only [code,eval]
    refine ⟨inv_runPrims (pairAdd_wf (by omega)) h,?_,?_⟩
    · intro k hk; unfold before at hk; exact pairAdd_keep (by omega)
    · rw [pairAdd_spec (by omega) (by omega) (by omega),h0,add_zero]
  | sum v =>
    change ∀ i,arg d (v i).left∧arg d (v i).right∧arg d (v i).base at hl
    obtain ⟨hi,hk,he⟩:=roll_spec v (fun i => ⟨(hl i).1.1,(hl i).2.1.1,(hl i).2.2.1⟩) h
    simp only [code,eval,runPrims_append]
    refine ⟨inv_runPrims (pairAdd_wf (by omega)) hi,?_,?_⟩
    · intro k hp; unfold before at hp
      exact (pairAdd_keep (by omega)).trans (hk k hp.1)
    · rw [pairAdd_spec (by rw [size_runPrims];omega) (by omega) (by omega),he,
          hk.pair 32 le_rfl,h0,add_zero]
def series (d:ℕ):(n:ℕ)→(Fin n→Line b)→List Prim
  | 0,_ => []
  | k+1,v => series d k (fun i => v i.castSucc) ++ (v (Fin.last k)).code (d+2*k)
def table (d:ℕ) (x:Fin n→F) (M:Mem) := ∀ i,readPair M (d+2*i.val)=x i
theorem series_spec (v:Fin n→Line b) (hv : ∀ i,(v i).legal d) (hd:36≤d)
    (hu:d+2*n≤256) (h:Inv M) (h0:readPair M 32=0) :
    let N:=runPrims (series d n v) M
    Inv N∧eqUntil d M N∧table d (fun i => (v i).eval M) N:=by
  induction n with
  | zero =>
    rw [series,runPrims_nil]
    exact ⟨h,fun _ _ => rfl,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨hi,hk,ht⟩:=ih (fun i => v i.castSucc) (fun i => hv i.castSucc) (by omega)
    obtain ⟨hi',hk',he⟩:=Line.run _ (hv (Fin.last n)) hd
      (j:=d+2*n) (by omega) (by omega) hi ((hk.read (i:=32) (by unfold arg;omega)).trans h0)
    simp only [series,runPrims_append]
    refine ⟨hi',?_,?_⟩
    · intro i hip
      exact (hk' i (by unfold before at *;omega)).trans (hk i hip)
    · intro i
      induction i using Fin.lastCases with
      | last => exact he.trans (Line.stable (hv _) hk)
      | cast i =>
        have hl:eqUntil (d+2*n) _ _:=hk'
        exact (hl.read (i:=d+2*i.val) (by unfold arg;omega)).trans (ht i)
end
end ProjectedRow.Fold
