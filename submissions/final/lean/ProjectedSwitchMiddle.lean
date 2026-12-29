import ProjectedSwitchStable
namespace Lvm6.ProjectedSwitch.Last
open LeanVM.Parameters Finset ProjectedMatrix.Puncture
open ProjectedSampling ProjectedLedger ProjectedParser ProjectedTranscript RecursionFast
open ProjectedShort (named BoundRoot Plan answer Wide)
open Lvm (FE2 FK)
open Lvm.FS (Bytes)
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 8192
abbrev Index:=Fin (2^21)
abbrev Folds:=State E2 2 4096 (2^21)
abbrev Start:=State E2 16 4096 (2^21)
abbrev Tape:=Stream .middle
abbrev Later (n:ℕ):=Digest→Tape→Plan n
abbrev querySet:=Query.querySet (a:=.middle)
abbrev uniq:=Query.uniq (a:=.middle)
abbrev Data:=Fin 4096→E2
abbrev Test:=ProjectedScalar.Probe.Table E2 12
def fieldAt (b:Bytes) (off:ℕ):FE2 :=
  ⟨FK.ofBytes (word8 b off),FK.ofBytes (word8 b (off+8))⟩
def decode (b:Bytes) (i:Fin 16) :=
  ProjectedTerminal.readProjected (fieldAt b (16*i.val))
theorem read_limbs (b:Bytes) (off:ℕ) :
    ProjectedTerminal.readProjected (fieldAt b off) =
      ProjectedPack.pair (FK.toBF64 (FK.ofBytes (word8 b off)))
        (FK.toBF64 (FK.ofBytes (word8 b (off+8)))):=by
  simp only [ProjectedTerminal.readProjected,fieldAt,ProjectedPack.pair]
def word (L:Log) (root:Digest):Partial :=
  fun j => (namedBody .middle L root j.val).map decode
variable {P T U:Log} {root:Digest} {v:Tape} {rs:List OpenRow}
theorem stable_word (h : ¬Bad (P ++ T)) (hr:present P root) :
    word (P ++ T) root=word P root:=by
  funext j
  rw [word,word,stable_body h hr]
def folded (Q:Folds) (x:E2) (j:Index):=Q.Y 0 j + x * Q.Y 1 j
def canonical (P:Log) (root:Digest) (Ω:Finset Index) (f:Index→E2)
    (read:OpenRow→E2):Prop :=
  ∀ j:Index,∀ row:OpenRow,j.val=row.index →
    (∃ p,decodeBody .middle p=some row.body) →
    ∀ d,named P .middle root (height .middle) row.index
      (leafKey .middle row.index row.setup row.body,d)→j∈Ω∧read row=f j
def readFolded (A:Fin 8→Fin 8→E2) (B:Fin 4→Fin 4→E2)
    (C:Fin 2→Fin 2→E2) (x:E2) (row:OpenRow) :=
  atPoint A B C x (decode row.body)
theorem canonical_fold (hl : ¬Bad P) (root:Digest) {Q:Folds}
    {A:Fin 8→Fin 8→E2} {B:Fin 4→Fin 4→E2} {C:Fin 2→Fin 2→E2}
    (ht:Q.Y=layers A B C (received (word P root))) (x:E2) :
    canonical P root (sites (word P root)) (folded Q x) (readFolded A B C x):=by
  rintro j row hj ⟨p,h⟩ d hn
  have hw:word P root j=some (decode row.body):=by
    rw [word,hj,named_body hl h hn]
    rfl
  constructor
  · simp only [sites,mem_filter,mem_univ,hw,Option.isSome_some,true_and]
  · rw [readFolded,folded,ht,← atPoint_eq]
    have he:(fun i => received (word P root) i j)=decode row.body:=by
      funext i
      rw [received,hw]
      rfl
    rw [he]
open ProjectedMatrix (shearP readShear)
def readQuery (t₀:Fin 32→E2) (x₀:E2) (t₁:Fin 16→E2) (x₁:E2) (t₂:Fin 3→E2)
    (x:E2):=readFolded (shearP (by decide:4≤8) (readShear 0 8 t₀) x₀)
      (shearP (by decide:4≤4) (readShear 0 4 t₁) x₁) (traceP (tripleOrder E2 t₂)) x
theorem canonical_prefix (h : ¬Bad ((P ++ T) ++ U)) (hr:BoundRoot P root)
    (hm:Authenticated ((P ++ T) ++ U) .middle root (List.ofFn v) rs)
    (Q:Folds) (t₀:Fin 32→E2) (x₀:E2) (t₁:Fin 16→E2) (x₁:E2) (t₂:Fin 3→E2) (x:E2)
    (hy:Q.Y=layers (shearP (by decide:4≤8) (readShear 0 8 t₀) x₀)
      (shearP (by decide:4≤4) (readShear 0 4 t₁) x₁) (traceP (tripleOrder E2 t₂))
      (received (word P root))) :
    canonical (P ++ T) root (sites (word P root)) (folded Q x)
      (readQuery t₀ x₀ t₁ x₁ t₂ x):=by
  have hp:=prefix_of_auth h hr hm
  have h':=clean_prefix h
  have he:=stable_word h' hp
  rw [← he] at hy ⊢
  dsimp only [readQuery]
  exact canonical_fold h' root hy x
end
end Lvm6.ProjectedSwitch.Last
