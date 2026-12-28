import PrivateRoot


namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.Balanced
open Layer Adaptive.DensePruning Finset LeanVM.Parameters Recovery
open scoped Classical
noncomputable section
set_option maxRecDepth 6000

variable {L pre tail : Log} {j : Fin L.length} {l : Layer} {root a : Digest} {q : ByteArray}

theorem trial_frozen_prefix (e : TrialRoot l L root j) (eq : L = (pre ++ [(q,a)]) ++ tail)
    (early : j.val < pre.length) : frozenPrefix pre root = L.take (j.val+1) := by
  have sub : pre = L.take pre.length := by rw [eq,List.append_assoc,List.take_left]
  have mem : root ∈ pre.map Prod.snd := by
    obtain ⟨x,y,h⟩ := e.query
    rw [sub]
    exact List.mem_map.mpr ⟨_,List.mem_iff_getElem.mpr ⟨j.val,by simp; omega,
      by rw [List.getElem_take,h]⟩,rfl⟩
  let i := (pre.map Prod.snd).idxOf root
  have hi : i < pre.length := by simpa [i] using List.idxOf_lt_length_iff.mpr mem
  have val : pre[i].2 = root := by
    simpa only [List.getElem_map] using List.getElem_idxOf (List.idxOf_lt_length_iff.mpr mem)
  have get : pre[i] = L[i]'(by rw [eq]; simp; omega) := by
    have h : (L.take pre.length)[i]'(by rw [← sub]; exact hi) = pre[i] := by simp only [← sub]
    rw [← h]
    rw [List.getElem_take]
  rw [get] at val
  have same := congrArg Fin.val (e.unique ⟨i,by rw [eq]; simp; omega⟩ val)
  change pre.take (i+1) = _
  change i = j.val at same
  rw [same,sub,List.take_take,min_eq_left early]

end
end Packed674.Machine

namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Recovery Layer
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000
noncomputable section

variable {L t pre tail : Log} {m p : Nat} {s : Digest} {v : Proof} {q : ByteArray}
    {k : Fin 3} {initial : Digest × Array Packed674.Sample} {c u : Wire.Cursor}
    {j : Fin L.length} {root : Digest} {l : Layer}

theorem trial_frozen_sub (e : TrialRoot l L root j) (eq : L = pre ++ tail)
    (early : j.val < pre.length) : frozenPrefix pre root = L.take (j.val+1) := by
  have sub : pre = L.take pre.length := by rw [eq,List.take_left]
  have mem : root ∈ pre.map Prod.snd := by
    obtain ⟨x,y,h⟩ := e.query
    rw [sub]
    exact List.mem_map.mpr ⟨_,List.mem_iff_getElem.mpr ⟨j.val,by simp; omega,
      by rw [List.getElem_take,h]⟩,rfl⟩
  let i := (pre.map Prod.snd).idxOf root
  have hi : i < pre.length := by simpa [i] using List.idxOf_lt_length_iff.mpr mem
  have val : pre[i].2 = root := by
    simpa only [List.getElem_map] using List.getElem_idxOf (List.idxOf_lt_length_iff.mpr mem)
  have get : pre[i] = L[i]'(by rw [eq]; simp; omega) := by
    have h : (L.take pre.length)[i]'(by rw [← sub]; exact hi) = pre[i] := by simp only [← sub]
    rw [← h]
    rw [List.getElem_take]
  rw [get] at val
  have same := congrArg Fin.val (e.unique ⟨i,by rw [eq]; simp; omega⟩ val)
  change pre.take (i+1) = _
  change i = j.val at same
  rw [same,sub,List.take_take,min_eq_left early]
end
end Packed674.Machine.Chain

namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.Balanced
open Layer Adaptive.DensePruning Finset LeanVM.Parameters Recovery PackedTable Table
open scoped Classical
noncomputable section
set_option maxRecDepth 7000

def TrialRootIn (pre : Log) (root : Digest) (k : Fin 3) : Prop :=
  ∃ x y, (Columns14.Trial.pair (tree k) 1 x y,root) ∈ pre

def trialRootLayer (pre : Log) (root : Digest) : Fin 3 :=
  if h : ∃ k, TrialRootIn pre root k then h.choose else 0

theorem TrialRootIn.classify {pre : Log} {root : Digest} {k : Fin 3}
    (h : TrialRootIn pre root k) (clean : ¬FullBad pre) : trialRootLayer pre root = k := by
  have ex : ∃ j, TrialRootIn pre root j := ⟨k,h⟩
  rw [trialRootLayer,dite_eq_left ex]
  obtain ⟨x,y,h₁⟩ := ex.choose_spec
  obtain ⟨a,b,h₂⟩ := h
  have nd : (pre.map Prod.snd).Nodup := Classical.byContradiction fun e => clean (.inr (.inl e))
  have eq := congrArg (fun z : ByteArray × Digest => mchgHdr5Parts z.1)
    (List.inj_on_of_nodup_map nd h₁ h₂ rfl)
  have bound (l : Layer) : 1 < 2*Columns14.Trial.sites l := by cases l <;> decide
  simp only [Columns14.Trial.pair,trial_index_parts _ _ (bound _),Option.some.injEq,Prod.mk.injEq] at eq
  have idx : ∀ i : Fin 3, (tree i).idx = i.val := by intro i; fin_cases i <;> rfl
  simp only [idx] at eq
  apply Fin.ext
  omega

end
end Packed674.Machine
