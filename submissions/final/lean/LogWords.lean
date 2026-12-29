import RhsRecover
import ProjectedSwitchMiddle
namespace ProjectedRow.LogWords
open RecursionFast Lvm.X Lvm6.X ProjectedRow.Channels ProjectedRow.Delivery
open Lvm6.ProjectedParser Lvm6.ProjectedSwitch
open ProjectedTranscript Lvm6.ProjectedLedger
open Lvm.FS (Bytes)
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
attribute [local irreducible] semXIR rd runPrims Fintype.card Finset.univ
def cell (b:Bytes) (i:ℕ):BitVec 64 :=
  (Lvm.FK.ofBytes (word8 b (8*i))).val.toBitVec
def crop (t:BitVec 64):BitVec 64 :=
  raw (Lvm6.ProjectedPack.low (Lvm.FK.toBF64 ⟨UInt64.ofBitVec t⟩)).val
def canonicalCell (b:Bytes) (i:ℕ):=if i=23 then crop (cell b i) else cell b i
theorem outer_read (b:Bytes) (i:Fin 24) :
    raw ((decode b).payload i)=canonicalCell b i.val:=by
  rw [Lvm6.ProjectedPack.Wire.payload,canonicalCell]
  split
  · rename_i h
    rw [ite_eq_right (by omega)]
    rfl
  rename_i h
  have hi:i=23:=Fin.ext (by change i.val=23;omega)
  subst i
  rw [ite_eq_left (show (23:Fin 24).val=23 by decide)]
  have he:=Lvm6.ProjectedPack.short.apply_symm_apply (Lvm6.ProjectedPack.low (payload b 23))
  exact congrArg (fun t : ↥Lvm6.ProjectedPack.H => raw t.val) he
theorem canonical_leaf (p:Leaf) (i:Fin 24) :
    canonicalCell p.body i.val=cell p.body i.val:=by
  rw [← outer_read,decode_body,← payload_eq]
  rfl
theorem middle_read (b:Bytes) (i:Fin 16) (l:Fin 2) :
    raw (coords (Last.decode b i) l)=cell b (i.val*2+l.val):=by
  rw [Last.decode,Last.read_limbs,cell]
  change raw (Lvm6.ProjectedPack.limb _ _)=_
  fin_cases l
  · simp only [Lvm6.ProjectedPack.limb,Lvm6.ProjectedPack.convert_pair]
    rw [show 8*(i.val*2+0)=16*i.val by omega]
    rfl
  · simp only [Lvm6.ProjectedPack.limb,Lvm6.ProjectedPack.convert_pair]
    rw [show 8*(i.val*2+1)=16*i.val+8 by omega]
    rfl
variable {P:Log} {root:Digest} {M:Mem}
theorem outer_cache {p:Site} {b:Bytes}
    (h:namedBody .outer P root p.val=some b) (i:ℕ) (hi:i < 24) :
    bigCache (wires P root) p i=canonicalCell b i:=by
  rw [bigCache,dite_eq_left hi,wires,h]
  exact outer_read b ⟨i,hi⟩
theorem middle_cache {p:Last.Index} {b:Bytes}
    (h:namedBody .middle P root p.val=some b) (i:ℕ) (hi:i < 32) :
    midCache (received (Last.word P root)) p i=cell b i:=by
  rw [midCache,dite_eq_left hi]
  let a:=finProdFinEquiv.symm (show Fin (16*2) from ⟨i,hi⟩)
  have he:a.1.val*2+a.2.val=i:=by
    have e:=congrArg Fin.val (finProdFinEquiv.apply_symm_apply
      (show Fin (16*2) from ⟨i,hi⟩))
    change a.2.val + 2*a.1.val=i at e
    omega
  simp only [received,Last.word,h,Option.map_some,Option.getD_some]
  exact (middle_read b a.1 a.2).trans (congrArg (cell b) he)
theorem outer_ready {L:Map .first} {S:Finset Site} (hm:Filter.marks S L.f M)
    (h : ∀ p∈S,∃ b,namedBody .outer P root p.val=some b ∧
      ∀ i,i < 24→ rd M (L.c+p.val*24+i)=canonicalCell b i) :
    ready L S (bigCache (wires P root)) M:=by
  refine ⟨hm,?_⟩
  intro p hp i hi
  obtain ⟨b,hb,hc⟩:=h p hp
  exact (hc i hi).trans (outer_cache hb i hi).symm
theorem middle_ready {L:Map .middle} {S:Finset Last.Index} (hm:Filter.marks S L.f M)
    (h : ∀ p∈S,∃ b,namedBody .middle P root p.val=some b ∧
      ∀ i,i < 32→ rd M (L.c+p.val*32+i)=cell b i) :
    ready L S (midCache (received (Last.word P root))) M:=by
  refine ⟨hm,?_⟩
  intro p hp i hi
  obtain ⟨b,hb,hc⟩:=h p hp
  exact (hc i hi).trans (middle_cache hb i hi).symm
end
end ProjectedRow.LogWords
