import RhsDelivery
namespace ProjectedRow.Recode
open RecursionFast Lvm.X Lvm6.X Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk
open Quad.Tasks Quad.Tasks.Inner Quad.Tasks.Inner.Physical FFT
open SuffixCheckBridge.Matrix SuffixCheckBridge.Matrix.X
open ProjectedRow.Collect (length)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
def flags:Stage→ℕ | .first => 2^27 | .middle => 2^29
def lanes:Stage→ℕ | .first => 4 | .middle => 2
def folded (j:Stage):=flags j + (if j = .first then 40 else 42) * length j
def encoded (j:Stage):=flags j + (if j = .first then 44 else 46) * length j
def trans (j:Stage):=flags j + 48 * length j
def scratch (j:Stage):=trans j + 4 * 2^bits j
def source (j:Stage):=trans j + 5 * 2^bits j
def transAt (j:Stage) (lane i:ℕ):=trans j + lane * 2^bits j + i
def sourceAt (j:Stage) (lane i:ℕ):=source j + lane * 2^depth j + i
def foldedAt (j:Stage) (lane i:ℕ):=folded j + lane * length j + i
def encodedAt (j:Stage) (lane i:ℕ):=encoded j + lane * length j + i
abbrev Input (j:Stage):=Fin (lanes j)→VectorAt K (depth j)
def Seeds (j:Stage) (v:Input j) (M:Mem) :=
  ∀ (l:Fin (lanes j)) (i:Fin (2^depth j)),
    Geo.Cell (small j) M (sourceAt j l.val i.val) (v l i)
def atSite (j:Stage) (v:VectorAt K (depth j)) (i:ℕ) :=
  transform (shifts beta (depth j)) (depth j) v (curve.x (addr (bits j) i • Physical.base))
def Transformed (j:Stage) (v:Input j) (M:Mem) :=
  ∀ (l:Fin (lanes j)) (i:Fin (2^bits j)),
    Geo.Cell (small j) M (transAt j l.val i.val) (atSite j (v l) i.val)
end
end ProjectedRow.Recode
