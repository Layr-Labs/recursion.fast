import RhsLoop
import RowScan
import RowChannels
namespace ProjectedRow.Delivery
open RecursionFast Lvm.X Lvm6.X Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk
open SuffixCheckBridge.Matrix SuffixCheckBridge.Matrix.X
open ProjectedRow.Collect (count length)
open ProjectedRow.Channels
open Finset
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 8000
structure Map (j:Stage) where
  f:ℕ
  a:ℕ
  b:ℕ
  c:ℕ
  lo:2^27≤f
  gap:f+length j≤a
  box:a+length j≤b
  cut:b+length j*tapWords j≤c
  hi:c+length j*Rhs.sourceWidth j+14≤2^32
variable {j:Stage} (L:Map j) {s:St} {M N:Mem}
def defaultMap (j:Stage):Map j :=
 ⟨2^27,2^27+2^22,2^27+2*2^22,2^27+14*2^22,
  le_rfl,by cases j <;> decide,by cases j <;> decide,
  by cases j <;> decide,by cases j <;> decide⟩
theorem Map.filter:Filter.Layout (length j) L.a L.f :=
  ⟨L.lo,L.gap,L.box.trans (by have:=L.cut;have:=L.hi;omega)⟩
theorem Map.matrix:Collect.Window j L.a L.b:=by
  have hlo:=L.lo
  have hgap:=L.gap
  have hbox:=L.box
  have hcut:=L.cut
  have hhi:=L.hi
  have hc:count j≤length j:=by cases j <;> decide
  exact ⟨by omega,by omega,by omega⟩
theorem Map.rhs:Rhs.Window j L.a L.c :=
  ⟨L.matrix.alo,L.matrix.ahi.trans (by have:=L.cut;omega),L.hi⟩
abbrev Domain (j:Stage):=Fin (length j)
abbrev Cache (j:Stage):=Domain j→ℕ→Word
def order (S:Finset (Domain j)) (hs:count j≤S.card):Fin (count j) ↪ Domain j :=
  (Fin.castLEEmb hs).trans (S.orderEmbOfFin rfl).toEmbedding
def plan (W:Cache j) (Q:Fin (count j) ↪ Domain j):Rhs.Plan j :=
  ⟨fun i => (Q i).val,fun i => (Q i).isLt,fun i => W (Q i)⟩
def ready (S:Finset (Domain j)) (W:Cache j) (M:Mem) :=
  Filter.marks S L.f M ∧ ∀ p∈S,∀ k,k < Rhs.sourceWidth j →
    rd M (L.c+p.val*Rhs.sourceWidth j+k)=W p k
def dispatch:XIR := .seq (Filter.scan (length j) L.a L.f).ir (Rhs.build j L.a L.c).ir
structure Done (P:Rhs.Plan j) (M N:Mem):Prop where
  ok:Inv N
  cells : ∀ i,Rhs.Correct P N i
  indices : ∀ i,rd N (L.a+i.val)=toWord (P.index i)
  keep : ∀ k,2^27≤k→k < 2^33+2^19→(k < L.a∨L.a+length j≤k) →
     Rhs.separate j (count j) k→ rd N k=rd M k
attribute [local irreducible] semXIR rd runPrims
theorem spec (I:Array Word) (hv:Inv s.M) (hr:2^34≤s.M.size)
    {S:Finset (Domain j)} (hs:count j≤S.card)
    {W:Cache j} (h:ready L S W s.M) :
    Done L (plan W (order S hs)) s.M (semXIR I (dispatch L) s).M:=by
  let t:=semXIR I (Filter.scan (length j) L.a L.f).ir s
  obtain ⟨hi,hp,hk⟩:=Filter.scan_spec S I hv hr L.filter h.1
  have ht:2^34≤t.M.size:=by unfold t; rw [size_sem];exact hr
  have he (i:Fin (count j)):rd t.M (L.a+i.val)=toWord (order S hs i).val :=
    hp (Fin.castLE hs i)
  have source:Rhs.Supplies (plan W (order S hs)) L.a L.c t.M:=by
    intro i
    refine ⟨he i,?_⟩
    intro k hl
    let p:=order S hs i
    have hh:p∈S:=S.orderEmbOfFin_mem rfl (Fin.castLE hs i)
    have h₁:=L.box
    have h₂:=L.cut
    have h₃:=L.matrix.alo
    exact (hk (L.c+p.val*Rhs.sourceWidth j+k) (by omega)
      (.inr (by omega))).trans (h.2 p hh k hl)
  have g:=Rhs.build_spec (s:=t) I hi ht L.rhs source
  rw [dispatch,semXIR_seq]
  refine ⟨g.valid,fun i => g.done i i.isLt,?_,?_⟩
  · intro i
    have h₁:=L.rhs.alo
    have h₂:=L.rhs.ahi
    have h₃:=L.rhs.bhi
    exact (g.low le_rfl _ (by omega) (by omega)).trans (he i)
  intro k lo _ sep hsep
  exact (g.keep _ (by omega) hsep).trans (hk _ (by omega) sep)
theorem Done.setup {P:Rhs.Plan j} (h:Done L P M N) {k:ℕ}
    (hk:L.b≤k) (hu:k < 2^32):rd N k=rd M k:=by
  have hl:=L.matrix.alo
  have hd:=L.box
  exact h.keep k (by omega) (by omega) (.inr (by omega)) fun _ hi =>
    .inl (hu.trans_le (Rhs.bounds hi).1)
theorem outer_price (L:Map .first) :
    Fixed (dispatch L) (16+(2^22)*15+3172296866+1) 0 (32+1646+1) :=
  (Filter.scan_fixed L.a L.f (by decide:2^22 < 2^64)).seq (Rhs.outer_fixed _ _)
theorem middle_price (L:Map .middle) :
    Fixed (dispatch L) (16+(2^21)*15+6350414+1) 0 (32+75+1) :=
  (Filter.scan_fixed L.a L.f (by decide:2^21 < 2^64)).seq (Rhs.middle_fixed _ _)
end
end ProjectedRow.Delivery
