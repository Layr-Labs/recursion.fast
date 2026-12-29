import ProjectedSetupAveraging
import ProjectedPaths
namespace Lvm6.ProjectedSetup
open Finset RecursionFast Quad.Pending ProjectedParser ProjectedLedger ProjectedTranscript
open Lvm.FS
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
abbrev O:=Fin (2^22)
abbrev M:=Fin (2^21)
abbrev Index:=(O × Fin 3) ⊕ M
abbrev Both:=Tape Index
abbrev Site:=O ⊕ M
def keyAt:Index→ByteArray
  | .inl (j,i) => setupKey .outer j i
  | .inr j => setupKey .middle j 0
def header:Index→ℕ
  | .inl (_,i) => 0x3153525100000000 + i
  | .inr _ => 0x7273700000000000 + 4096*65536 + 20*256 + 8
def number:Index→ℕ
  | .inl (j,_) => j
  | .inr j => j
theorem spec (i:Index):keyAt i=toQ (enc64 (header i) ++ enc64 (number i) ++ [0x43]):=by
  cases i <;> rfl
private theorem headerAt (i:Index):wordAt (keyAt i) 0=header i:=by
  rw [spec,List.append_assoc]
  exact word_at (header i) [] (enc64 (number i) ++ [0x43]) rfl (by rcases i with ⟨j,b⟩|j <;> simp only [header] <;> omega)
private theorem numberAt (i:Index):wordAt (keyAt i) 8=number i:=by
  rw [spec]
  exact word_at (number i) (enc64 (header i)) [0x43] (enc64_length _) (by rcases i with ⟨j,b⟩|j <;> simp only [number] <;> omega)
def address:Index ↪ ByteArray where
  toFun:=keyAt
  inj':=by
    intro i j h
    have h1:=(headerAt i).symm.trans ((congrArg (fun q => wordAt q 0) h).trans (headerAt j))
    have h2:=(numberAt i).symm.trans ((congrArg (fun q => wordAt q 8) h).trans (numberAt j))
    rcases i with ⟨k,b⟩|k <;> rcases j with ⟨l,c⟩|l <;> simp only [number,header] at *
    · exact congrArg Sum.inl (Prod.ext (Fin.ext h2) (Fin.ext (Nat.add_left_cancel h1)))
    · omega
    · omega
    · exact congrArg Sum.inr (Fin.ext h2)
theorem role (i:Index):select (address i) = .setup:=by
  rcases i with ⟨k,b⟩|k <;> exact role_setup ..
theorem other (t:Both) (q:ByteArray) (d:Digest) (h:select q ≠ .setup) :
    answer address t q d=d :=
  answer_other address t q d (fun ⟨i,he⟩ => h ((congrArg select he).trans (role i)))
def stage:Site→Stage
  | .inl _ => .outer
  | .inr _ => .middle
def row:Site→ℕ
  | .inl j => j
  | .inr j => j
def blocks:Site→List Index
  | .inl j => [.inl (j,0),.inl (j,1),.inl (j,2)]
  | .inr j => [.inr j]
def values (s:Site) (t:Both):=(blocks s).map t
theorem blocks_spec (s:Site) :
    setupKeys (stage s) (row s)=(blocks s).map address:=by cases s <;> rfl
private theorem defined {L:Log} (h:(L.map Prod.fst).Nodup) (k:ByteArray) (d:Digest)
    (hk:(k,d)∈L):lookup L k=some (k,d):=by
  induction L with
  | nil => simp at hk
  | cons p L ih =>
    rw [List.map_cons,List.nodup_cons] at h
    rcases List.mem_cons.mp hk with hp|hp
    · subst p
      simp [lookup]
    · have hn:p.1≠k:=fun he => h.1 (List.mem_map.mpr ⟨(k,d),hp,he.symm⟩)
      simpa [lookup,hn] using ih h.2 hp
private theorem recorded {L:Log} (h:(L.map Prod.fst).Nodup)
    {t:Both} (ht:agrees address L t) (is:List Index) (ds:List Digest)
    (hds:List.Forall₂ (fun k d => (k,d)∈L) (is.map address) ds) :
    ds=is.map t:=by
  induction is generalizing ds with
  | nil => cases hds; rfl
  | cons i is ih =>
    rw [List.map_cons] at hds
    cases hds with
    | cons hx hy =>
      rw [List.map_cons,ht i _ (defined h _ _ hx),ih _ hy]
theorem leaf_values {L:Log} (h:(L.map Prod.fst).Nodup)
    {t:Both} (ht:agrees address L t) (s:Site) {v:OpenRow}
    (hi:v.index=row s) (hv:LeafLog L (stage s) v):v.setup=values s t:=by
  have hds:=hv.setup
  rw [hi,blocks_spec] at hds
  exact recorded h ht _ _ hds
end
end Lvm6.ProjectedSetup
