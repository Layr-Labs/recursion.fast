import ProjectedRecode
namespace ProjectedRow.Recode
open RecursionFast Lvm.X Lvm6.X Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk
open Quad.Tasks Quad.Tasks.Inner Quad.Tasks.Inner.Physical FFT
open SuffixCheckBridge.Matrix SuffixCheckBridge.Matrix.X
open ProjectedRow.Collect (length)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
def root:Stage→ℕ | .first => 2^31 | .middle => 2^31 + 2^29
def leaf:Stage→ℕ | .first => root .first + 22 * 2^23 | .middle => root .middle + 21 * 2^23
def setupBase:Stage→ℕ | .first => 2^30 | .middle => 2^30 + 2^26
def setupCount:Stage→ℕ | .first => 3 | .middle => 1
def setupSlot (j:Stage) (i k:ℕ):=setupBase j + setupCount j*i + k
def available (j:Stage) (M:Mem) (i:ℕ) :=
  rd M (leaf j + i)≠0 ∧
  ∀ k < setupCount j,rd M (setupSlot j i k)≠0∧rd M (setupSlot j i k) < rd M (root j)
abbrev WordArray (j:Stage):=Fin (length j)→Fin (lanes j)→K
def Present (j:Stage) (Ω:Finset (Fin (length j))) (M:Mem):Prop :=
  ∀ i:Fin (length j),i∈Ω↔available j M i.val
def Received (j:Stage) (Ω:Finset (Fin (length j))) (f:WordArray j) (M:Mem) :=
  ∀ i∈Ω,∀ l:Fin (lanes j),Geo.Cell (small j) M (foldedAt j l.val i.val) (f i l)
def Produced (j:Stage) (Ω:Finset (Fin (length j))) (f:WordArray j) (M:Mem) :=
  ∀ i∈Ω,∀ l:Fin (lanes j),Geo.Cell (small j) M (encodedAt j l.val i.val) (f i l)
def matchesAt (j:Stage) (Ω:Finset (Fin (length j))) (f g:WordArray j) :=
  Ω.filter fun i => g i=f i
end
end ProjectedRow.Recode
