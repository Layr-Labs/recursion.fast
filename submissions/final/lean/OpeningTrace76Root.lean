import OpeningTrace76Blocks
namespace Trial.Entry.Opening.Trace.Auth
open RecursionFast Lvm Lvm.FS Packed674 Packed674.Wire Columns14.Reader
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind
variable {l : Layer} {L : Log} {root : Digest} {cs : Pairs} {poly : Array FE2}
    {c t : Cursor} {out : Nat × Array Packed674.Sample} {j i : Fin L.length}
theorem Linked.preimage {i : Nat} {d : Digest} (h : Linked l root L i d) :
    (i = 1 ∧ d = root) ∨ ∃ a b, (pair l 1 a b,root) ∈ L := by
  induction h with
  | top => exact .inl ⟨rfl,rfl⟩
  | @left i a b d he _ ih | @right i a b d he _ ih =>
    right
    rcases ih with ⟨rfl,rfl⟩|h
    · exact ⟨a,b,he⟩
    · exact h
theorem Openings.preimage (h : Openings L l root cs poly c out t) :
    ∃ a b, (pair l 1 a b,root) ∈ L := by
  obtain ⟨_,_,_,len,ev,_⟩ := h
  generalize out.2 = rows at ev
  cases ev with
  | done => cases l <;> cases len
  | @step p _ _ _ _ _ _ _ _ _ op =>
    obtain ⟨hp,_,_,_,link⟩ := op
    have low := (leaf_range l p hp).1
    have big : 1 < sites l := by cases l <;> decide
    exact link.preimage.resolve_left (by rintro ⟨e,_⟩; omega)
structure RootEntry (l : Layer) (L : Log) (root : Digest) (j : Fin L.length) : Prop where
  query : ∃ a b, L[j.val] = (pair l 1 a b,root)
  successor : j.val+1 < L.length
  unique : ∀ i : Fin L.length, L[i.val].2 = root → i = j
theorem RootEntry.atRoot (e : RootEntry l L root j) : L[j.val].2 = root := by
  obtain ⟨_,_,eq⟩ := e.query
  rw [eq]
theorem Openings.root_entry (h : Openings L l root cs poly c out t)
    (seed : InWins root L[i.val].1) (clean : ¬FullBad L) :
    ∃ j, RootEntry l L root j ∧ j.val < i.val := by
  obtain ⟨a,b,mem⟩ := h.preimage
  obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp mem
  have early : j < i.val := by
    by_contra! h
    apply clean
    right; right
    refine ⟨i.val,j,h,hj,?_⟩
    rw [he]
    exact seed
  have nd : (L.map Prod.snd).Nodup := Classical.byContradiction fun e => clean (.inr (.inl e))
  refine ⟨⟨j,hj⟩,⟨⟨a,b,he⟩,by dsimp; omega,?_⟩,early⟩
  intro k hk
  have eq : (L.map Prod.snd)[k.val]'(by simp) = (L.map Prod.snd)[j]'(by simp; omega) := by
    simpa only [List.getElem_map,he] using hk
  exact Fin.ext (nd.getElem_inj_iff.mp eq)
theorem later_entry {initial : Digest × Array Packed674.Sample}
    (h : Success L (trialSeed l) c initial t)
    (size : (seedQuery c).size ≤ queryCap) :
    ∃ i : Fin L.length, L[i.val].1 = seedQuery c ∧
      Wire.ticket L[i.val].2 < fee (Opening.seedPrice l) ∧ InWins initial.1 L[i.val].1 := by
  unfold trialSeed at h
  obtain ⟨cap,u,hcap,h⟩ := success_bind h
  obtain ⟨_,v,hz,h⟩ := success_bind h
  obtain ⟨_,_,_,h⟩ := success_bind h
  obtain ⟨_,_,_,h⟩ := success_bind h
  obtain ⟨ss,w,_,ret⟩ := success_bind h
  obtain ⟨_,rfl,_,rfl⟩ := take_ok hcap
  obtain ⟨hn,mem,pass,_⟩ := group_ok hz
  have logged : (seedQuery c,v.st) ∈ L := by simpa only [seedQuery,Nat.add_assoc] using mem
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp logged
  refine ⟨⟨i,hi⟩,?_⟩
  dsimp only
  rw [eq]
  refine ⟨rfl,pass,?_⟩
  obtain ⟨rfl,_⟩ := pure_ok ret
  exact seed_window c (by simpa only [Nat.add_assoc] using hn) size
end Trial.Entry.Opening.Trace.Auth
