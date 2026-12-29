import ProjectedGatherLoop
import ProjectedRecodeRun
import ProjectedRecodeScan
namespace ProjectedRow.Recode
open RecursionFast Lvm.X Lvm6.X Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk
open Quad.Tasks Quad.Tasks.Inner Quad.Tasks.Inner.Physical FFT
open SuffixCheckBridge.Matrix SuffixCheckBridge.Matrix.X
open ProjectedRow.Collect (length)
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 5000
attribute [local irreducible] semXIR rd runPrims Machine.scalar Fintype.card Finset.univ
variable {j:Stage} {s:St} {M N:Mem}
def stage (j:Stage):XIR :=
  .seq (evaluate j).ir (.seq (Gather.program j).ir (Mark.scan j).ir)
theorem inputs_move {E:Gather.Answers j} {Ω:Finset (Fin (length j))}
    (he:Gather.inputs E Ω M)
    (hw : ∀ k,2^27≤k→k < encoded j→ rd N k=rd M k) :
    Gather.inputs E Ω N:=by
  intro p hp
  obtain ⟨ha,hb⟩:=he p hp
  obtain ⟨hl,hu,_⟩:=Gather.seed_bounds p
  refine ⟨?_,hb⟩
  generalize E p=a at ha ⊢
  cases a with
  | large ω i =>
    intro b l h
    rw [hw _ (by omega) (by omega)]
    exact ha b l h
  | small d =>
    intro l h
    rw [hw _ (by omega) (by omega)]
    exact ha l h
theorem present_move {Ω:Finset (Fin (length j))} (h:Present j Ω M)
    (hw : ∀ k,2^30≤k→ rd N k=rd M k):Present j Ω N:=by
  have h₁:2^30≤leaf j:=by cases j <;> decide
  have h₂:2^30≤setupBase j:=by cases j <;> decide
  have h₃:2^30≤root j:=by cases j <;> decide
  intro i
  rw [h i]
  simp (disch:=omega) only [available,setupSlot,hw]
theorem received_move {Ω:Finset (Fin (length j))} {f:WordArray j}
    (h:Received j Ω f M)
    (hw : ∀ k,2^27≤k→k < encoded j→ rd N k=rd M k):Received j Ω f N:=by
  intro p hp l
  have hb:2^27≤foldedAt j l.val p.val∧foldedAt j l.val p.val < encoded j:=by
    have:=l.isLt
    have:=p.isLt
    cases j <;> norm_num [foldedAt,folded,flags,encoded,lanes,length] at * <;> omega
  exact (h p hp l).move (hw _ hb.1 hb.2)
theorem stage_spec (I:Array Word) (hi:Inv s.M) (hr:2^34≤s.M.size)
    {v:Input j} {Ω:Finset (Fin (length j))} {f:WordArray j} {E:Gather.Answers j}
    (hx:Seeds j v s.M) (hp:Present j Ω s.M) (hf:Received j Ω f s.M)
    (he:Gather.inputs E Ω s.M) :
    let N:=(semXIR I (stage j) s).M
    Inv N∧Filter.marks (matchesAt j Ω f (Gather.table E v)) (flags j) N ∧
      ∀ k,2^27≤k→(k < flags j∨flags j + length j≤k) →
        (k < encoded j∨source j≤k)→ rd N k=rd s.M k:=by
  let t:=semXIR I (evaluate j).ir s
  let u:=semXIR I (Gather.program j).ir t
  have he₀:encoded j≤trans j:=by cases j <;> decide
  have ht₀:trans j≤source j:=by cases j <;> decide
  have hs₀:source j≤2^30:=by cases j <;> decide
  obtain ⟨ht,hv,hk⟩:=evaluate_spec I hi hr hx
  have he':Gather.inputs E Ω t.M :=
    inputs_move he fun k hl hu => hk k hl (.inl (by omega))
  have ht':2^34≤t.M.size:=by unfold t; rw [size_sem]; exact hr
  obtain ⟨hu,hg,hs⟩:=Gather.gather I ht ht' hv he'
  have keep (k) (hl:2^27≤k) (hb:k < encoded j∨source j≤k) :
      rd u.M k=rd s.M k :=
    (hs k hl (by unfold Gather.outside;omega)).trans (hk k hl (by unfold quiet;omega))
  have hu':2^34≤u.M.size:=by unfold u; rw [size_sem]; exact ht'
  have hp':Present j Ω u.M:=present_move hp (fun k h => keep k (by omega) (.inr (by omega)))
  have hf':Received j Ω f u.M:=received_move hf (fun k hl hu => keep k hl (.inl hu))
  obtain ⟨h₁,h₂,h₃⟩:=Mark.scan_spec I hu hu' hp' hf' hg
  rw [stage,semXIR_seq,semXIR_seq]
  exact ⟨h₁,h₂,fun k hl hk hb => (h₃ k (by omega) hk).trans (keep k hl hb)⟩
theorem gather_first:Fixed (Gather.program .first).ir
    (Gather.program .first).fuel 0 (Gather.program .first).size :=
  Dense.Op.valid (p:=Gather.program .first) (by decide +kernel)
theorem gather_middle:Fixed (Gather.program .middle).ir
    (Gather.program .middle).fuel 0 (Gather.program .middle).size :=
  Dense.Op.valid (p:=Gather.program .middle) (by decide +kernel)
theorem stage_first:Fixed (stage .first)
    (92857706109+((Gather.program .first).fuel+952107020+1)+1) 0
    (5701+((Gather.program .first).size+240+1)+1) :=
  outer_fixed.seq (gather_first.seq Mark.outer_fixed)
theorem stage_middle:Fixed (stage .middle)
    (32114746735+((Gather.program .middle).fuel+249561100+1)+1) 0
    (2661+((Gather.program .middle).size+132+1)+1) :=
  middle_fixed.seq (gather_middle.seq Mark.middle_fixed)
end
end ProjectedRow.Recode
