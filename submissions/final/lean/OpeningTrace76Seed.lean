import OpeningTrace76Run
namespace Trial.Entry.Opening.Trace
open RecursionFast Lvm Packed674 Packed674.BEEP Machine Machine.Future
open LeanVM.Parameters Lvm6 Lvm6.Balanced Adaptive
open Initial
set_option autoImplicit false
set_option maxHeartbeats 195000
set_option maxRecDepth 1000
noncomputable section
variable {L : Log} {w : Proof} {s : Initial.Data}
theorem finish_draws {n : Nat} {acc : Array Digest} {d : Digest}
    (h : (draws w n acc d).runLog L = some s) :
    ∃ ds : Draw n, ∃ z, Finish L (digestBytes d) z ds ∧
      s = Initial.build w (acc ++ (List.ofFn ds).toArray) z := by
  induction n generalizing acc d with
  | zero =>
    rw [draws,OProg.runLog] at h
    refine ⟨Fin.elim0,d,by rw [Finish],?_⟩
    simpa only [List.ofFn_zero,show ([] : List Digest).toArray = #[] by rfl,Array.append_empty] using (Option.some.inj h).symm
  | succ n ih =>
    rw [draws] at h
    obtain ⟨d',mem,next⟩ := Layer.query_inv h
    obtain ⟨ds,z,fin,out⟩ := ih next
    refine ⟨consDraw d' ds,z,finish_cons mem fin,?_⟩
    rw [List.ofFn_succ,consDraw,Fin.cons_zero,List.toArray_cons,Array.append_singleton_assoc]
    simp only [Fin.cons_succ]
    exact out
def seven (d : Fin 35 → E2) : ProbeVector 4 7 := fun i =>
  ((packProbes 3 7 d i).1,Fin.cons (packPadding 3 7 d i) (packProbes 3 7 d i).2)
theorem seven_read {cs : List Packed674.Sample} {fields : Fin 35 → E2} {i : Fin 7}
    (h : fullRead cs (seven fields i)) : readIn cs (packProbes 3 7 fields i) := by
  obtain ⟨s,hs,eq⟩ := h
  refine ⟨s,hs,Prod.ext ?_ ?_⟩
  · simpa only [seven,axes4] using congrArg Prod.fst eq
  · simpa only [seven,axes4,axes,Fin.tail_cons] using congrArg Fin.tail (congrArg Prod.snd eq)
private theorem seven_eq (value : Nat → FE2) (d : Fin 35 → E2) (i : Fin 7)
    (val_eq : ∀ k (hk : k < 35), (value k).toE2 = d ⟨k,hk⟩) :
    seven d i = ((value (5*i.val)).toE2,
      axes 4 ((List.range 4).map fun j => value (5*i.val+1+j))) := by
  have hi := i.isLt
  have e : i.val * (3+2) = 5*i.val := by omega
  have h (k : Nat) (hk : k < 35) : d ⟨k,hk⟩ = (value k).toE2 := (val_eq k hk).symm
  unfold seven packProbes packPadding
  dsimp only
  simp only [h,e]
  refine Prod.ext rfl ?_
  funext j
  fin_cases j <;> rfl
theorem sample_at (ds : Draw 35) (w : Proof) (last : Digest) (i : Fin 7) :
    fullRead (Initial.build w (List.ofFn ds).toArray last).samples.toList
      (seven (Wire.fieldOf ∘ ds) i) := by
  let value := fun (k : Nat) => readE (digestBytes (List.ofFn ds).toArray[k]!) 0
  let get := fun j => value (5*i.val+1+j)
  let a := (⟨value (5*i.val),(List.range 4).map get,readE (targets w) (16*i.val)⟩ : Packed674.Sample)
  refine ⟨a,?_,?_⟩
  · simp only [Initial.build,Array.toList_map,Array.toList_range]
    exact List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩
  have val_eq (k : Nat) (hk : k < 35) : (value k).toE2 = Wire.fieldOf (ds ⟨k,hk⟩) := by
    unfold value
    rw [getElem!_pos _ _ (by simpa using hk),List.getElem_toArray,List.getElem_ofFn]
    rfl
  exact seven_eq value (Wire.fieldOf ∘ ds) i val_eq
theorem seed {st : Digest} (h : (block w st).runLog L = some (some s)) :
    ∃ seg : Segment 35, seg.query = question w st ∧ seg.Observed L (Opening.seedPrice .first) ∧
      Finish L seg.query s.state seg.draw ∧
      s = Initial.build w (List.ofFn seg.draw).toArray s.state ∧
      ∀ i, fullRead s.samples.toList (seven seg.fields i) := by
  unfold block at h
  split at h
  · cases h
  obtain ⟨d,mem,h⟩ := Layer.query_inv h
  split at h
  · rename_i eligible
    rw [Lvm6.CompactB.OProg.runLog_bind,Option.bind_eq_some_iff] at h
    obtain ⟨r,run,same⟩ := h
    change some (some r) = some (some s) at same
    cases same
    obtain ⟨ds,z,fin,out⟩ := finish_draws run
    have chain := finish_cons mem fin
    let seg : Segment 35 := ⟨question w st,consDraw d ds⟩
    have eq : s = Initial.build w (List.ofFn seg.draw).toArray z := by
      change s = Initial.build w (List.ofFn (consDraw d ds)).toArray z
      rw [List.ofFn_succ,consDraw,Fin.cons_zero,List.toArray_cons]
      simp only [Fin.cons_succ]
      exact out
    have st_eq : s.state = z := by rw [eq]; rfl
    rw [st_eq]
    refine ⟨seg,rfl,⟨chain.record,?_⟩,chain,eq,?_⟩
    · change Wire.ticket (consDraw d ds 0) < Wire.fee 57318
      rw [consDraw,Fin.cons_zero]
      exact of_decide_eq_true eligible
    · intro i
      rw [eq]
      exact sample_at seg.draw w z i
  · cases h
end
end Trial.Entry.Opening.Trace
