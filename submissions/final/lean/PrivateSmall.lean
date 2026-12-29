import PrivateStart
import PrivateOutsideRoot

namespace Packed674.Columns14.PrivateEntry
open RecursionFast Lvm Lvm.FS Lvm6 Lvm6.Balanced Machine SharedChain Packed674.Wire
set_option autoImplicit false
set_option maxHeartbeats 280000
set_option maxRecDepth 15000

private theorem after_root {pi : Proof} {L : Log} {k : Fin 3} {r d : Digest}
    {j i : Fin L.length} (bytes : JointInput.RootBytes k pi r)
    (entry : Layer.TrialRoot (Machine.tree k) L r j)
    (actual : JointInput.RootBytes k pi d) (seed : TrialFrozenRoot (tree k) L d i) :
    ∃ n : Fin L.length, j.val < n.val ∧ L[n.val].1.size ≤ 2^20 := by
  have same := (Outside.root_eq bytes).symm.trans (Outside.root_eq actual)
  subst d
  obtain ⟨a,b,h⟩ := entry.query
  obtain ⟨n,hn,eq⟩ := List.mem_iff_getElem.mp (seed.early _ (List.mem_iff_getElem.mpr ⟨j.val,j.isLt,h⟩))
  rw [List.length_take] at hn
  rw [List.getElem_take] at eq
  have hj := congrArg Fin.val (entry.unique ⟨n,by omega⟩ (congrArg Prod.snd eq))
  change n = j.val at hj
  exact ⟨i,by omega,seed.small⟩

attribute [local irreducible] Internal.verify layout Internal.unpack Internal.expand
  Internal.frontClaim Internal.capture SharedChain.stage

theorem later_small {vk c : Digest} {pi : Proof} {L : Log} (clean : ¬ FullBad L)
    (hb : Cert.isB pi = true) (accepted : (dispatch vk c pi).runLog L = some true)
    (k : Fin 3) (r : Digest) (j : Fin L.length) (bytes : JointInput.RootBytes k pi r)
    (entry : Layer.TrialRoot (Machine.tree k) L r j) :
    ∃ i : Fin L.length, j.val < i.val ∧ L[i.val].1.size ≤ 2^20 := by
  obtain ⟨_,_,valid,ok⟩ := terminal_accepted hb accepted
  obtain ⟨len,logical,front,a,st,u,initial,last,r',eq,e,dec,exp,_,_,_,_,anchor,
    seeded,_,_,al,_,_,_,_,_,run,_⟩ := executed valid ok clean
  have slices : JointInput.Slices pi logical := ⟨len,(layout_spec valid dec exp).2.2⟩
  obtain ⟨_,pu,ku,_⟩ := BEEP.TrialProof.seed_run seeded anchor
  have src := Trial.Run.layout clean run slices ⟨seeded,anchor⟩ rfl rfl al pu ku
  obtain ⟨a',b',_,_,ea,eb,first,middle,_⟩ := run.stages
  have s₀ := SharedChain.frozen_seed (l := .first) seeded anchor clean (by change 0+72 ≤ queryCap; decide)
  fin_cases k
  · obtain ⟨_,s⟩ := s₀
    exact after_root bytes entry src.root₀ s
  · obtain ⟨i,s⟩ := SharedChain.frozen_next first clean
    refine after_root (i := i) bytes entry src.root₁ ?_
    rw [ea]
    exact s
  · obtain ⟨i,s⟩ := SharedChain.frozen_next middle clean
    refine after_root (i := i) bytes entry src.root₂ ?_
    rw [eb]
    exact s

end Packed674.Columns14.PrivateEntry
