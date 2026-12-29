import ProjectedSwitchCut
namespace Lvm6.ProjectedSwitch
open LeanVM.Parameters Finset RecursionFast
open ProjectedLedger ProjectedParser ProjectedMatrix ProjectedMatrix.Puncture
open ProjectedTranscript ProjectedShort ProjectedPending
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
variable {L:Log} {a:Stage} {root:Digest}
private theorem path_entry {d j:ℕ} {v:Digest}
    (hp:AuthPath L a root (d+1) j v) :
    ∃ q:ByteArray,(q,root)∈L∧parse q=some ⟨a,0,0⟩:=by
  induction d generalizing j v with
  | zero =>
    obtain ⟨l,r,z,_,hm,hh⟩:=hp
    rw [AuthPath,show widthAt a 0=256 by rfl,trim_root] at hh
    rw [hh.1,hh.2] at hm
    exact ⟨_,hm,parse_parent a (by cases a <;> decide) (by decide) l r⟩
  | succ d ih =>
    obtain ⟨l,r,z,_,_,hh⟩:=hp
    exact ih hh
theorem root_entry (hc : ¬Bad L) {v:ProjectedSampling.Stream a} {rs:List OpenRow}
    (hm:Authenticated L a root (List.ofFn v) rs) :
    present L root ∧ ∀ e∈L,e.2=root→parse e.1=some ⟨a,0,0⟩:=by
  let i:Fin a.draws:=⟨0,by cases a <;> decide⟩
  obtain ⟨row,_,_,_,hp⟩:=hm.cover (ProjectedShort.expansion_selected a v i)
  obtain ⟨d,hd⟩:=Nat.exists_eq_succ_of_ne_zero (show height a≠0 by cases a <;> decide)
  rw [hd] at hp
  obtain ⟨q,hq,hp'⟩:=path_entry hp
  refine ⟨⟨_,hq,rfl⟩,?_⟩
  rintro ⟨q',z⟩ he hz
  change z=root at hz
  subst z
  exact (prevKey_eq hc hq).symm.trans (prevKey_eq hc he) ▸ hp'
end
end Lvm6.ProjectedSwitch
