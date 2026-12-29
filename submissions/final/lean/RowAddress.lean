import RowDispatch
import PackedMiddle
namespace ProjectedRow.Collect
open RecursionFast Lvm.X Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk
open Quad.Tasks Quad.Tasks.Inner Quad.Tasks.Inner.Physical FFT
open SuffixCheckBridge.Matrix SuffixCheckBridge.Matrix.X
open Lvm6.ProjectedCode.Outer Branch Branch.Scan Tapping
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000
def count:Stage→ℕ | .first => 84186 | .middle => 12096
def length:Stage→ℕ | .first => 2^22 | .middle => 2^21
def area:Stage→ℕ | .first => Dense.matrixBase | .middle => Accum.Control.source
def stride:Stage→ℕ | .first => 32768 | .middle => 4128
def width (j:Stage):=countOut (small j) (depth j)
def pos (i:ℕ):=if i<68090 then i else i+6
def dst (j:Stage) (i:ℕ):=area j + pos i * stride j
def src (j:Stage) (b k:ℕ):=b + k * tapWords j
structure Window (j:Stage) (a b:ℕ):Prop where
  alo:2^27≤a
  ahi:a + count j≤b
  bhi:b + length j * tapWords j≤2^32
theorem gap {j:Stage} {r c:ℕ} (h:r < c):dst j r + width j≤dst j c:=by
  cases j
  · change 2^32 + pos r * 32768 + 32768≤2^32 + pos c * 32768
    unfold pos; split <;> split <;> omega
  change 2^33+2^26+pos r*4128 + 4096≤2^33+2^26+pos c*4128
  unfold pos; split <;> split <;> omega
theorem bounds {j:Stage} {r:ℕ} (h:r < count j) :
    2^32≤dst j r∧dst j r + width j≤2^34:=by
  cases j
  · change r < 84186 at h
    change 2^32≤2^32 + pos r * 32768∧2^32 + pos r*32768 + 32768≤2^34
    unfold pos; split <;> omega
  change r < 12096 at h
  change 2^32≤2^33+2^26+pos r*4128∧2^33+2^26+pos r*4128 + 4096≤2^34
  unfold pos; split <;> omega
theorem address {j:Stage} {a b k:ℕ} (h:Window j a b) (hk:k < length j) :
    2^27≤src j b k∧src j b k + tapWords j≤2^32:=by
  have hm:=Nat.mul_le_mul_right (tapWords j) hk
  rw [Nat.succ_mul] at hm
  obtain ⟨_,_,_⟩:=h
  unfold src
  omega
def calculate (j:Stage) (b:ℕ):List Prim :=
  [X.set 144 (tapWords j),X.set 145 b,.op .mul 160 143 144,.op .add 160 145 160,
   X.set 144 68089,.op .ltu 145 144 191,X.set 144 6,.op .mul 145 145 144,
   .op .add 145 191 145,X.set 144 (stride j),.op .mul 145 145 144,
   X.set 144 (area j),.op .add 31 144 145,
   .op .add 190 190 cOne,.op .add 191 191 cOne]
def setup (j:Stage) (b:ℕ):Dense.Op := .load 143 190 ;; .block (calculate j b)
def one (j:Stage) (b:ℕ):Dense.Op:=setup j b ;; dispatch j
def beginRows (j:Stage) (a:ℕ):=[X.set 190 a,X.set 191 0,X.set 192 (count j)]
def build (j:Stage) (a b:ℕ):Dense.Op :=
  .block (beginRows j a) ;; .repeatK 200 192 (count j) (one j b)
structure Here (a i:ℕ) (M:Mem):Prop where
  cursor:rd M 190=toWord (a+i)
  counter:rd M 191=toWord i
structure Prepared (M N:Mem) (j:Stage) (a b i k:ℕ):Prop where
  ok:Inv N
  update:Here a (i+1) N
  index:rd N 143=toWord k
  seed:rd N 160=toWord (src j b k)
  target:rd N 31=toWord (dst j i)
  keep : ∀ t,2^21≤t→ rd N t=rd M t
theorem pos_eval (i:ℕ) (hi:i < 2^64) :
    XOp.add.eval (toWord i)
      (XOp.mul.eval (XOp.ltu.eval (toWord 68089) (toWord i)) (toWord 6))=toWord (pos i):=by
  have hl:XOp.ltu.eval (toWord 68089) (toWord i)=if 68089 < i then toWord 1 else toWord 0:=by
    simp only [XOp.eval,toWord_lt_toWord (show 68089 < 2^64 by decide) hi]
    split <;> rfl
  rw [hl]
  split <;> rw [mul_toWord,add_toWord] <;> congr 1 <;> unfold pos <;> split <;> omega
theorem setup_spec (I:Array Word) {s:St} {j:Stage} {a b i k:ℕ}
    (h:Window j a b) (hi:i < count j)
    (hv:Inv s.M) (hs:2^34≤s.M.size)
    (hh:Here a i s.M) (hslot:rd s.M (a+i)=toWord k) :
    Prepared s.M (semXIR I (setup j b).ir s).M j a b i k:=by
  have hb:a+i < 2^64:=by obtain ⟨_,_,_⟩:=h;omega
  have hsmall:i < 2^64:=by omega
  have hc:rd s.M cOne=toWord 1:=hv.2 _ (by decide)
  have hw:WF (setup j b).ir:=by
    simp +decide [setup,Dense.Op.ir,calculate,X.set,WF,Prim.dst]
  have hnew:=inv_sem I hw hv
  refine ⟨hnew,⟨?_,?_⟩,?_,?_,?_,?_⟩
  all_goals
    try intro t ht
    simp (disch:=first | decide | omega | ((try simp only [size_set]);omega)) only
      [setup,Dense.Op.ir,semXIR,calculate,X.set,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,
       rd_set_self,hh.cursor,hh.counter,hslot,hc,toNat_toWord hb,pos_eval _ hsmall,add_toWord,mul_toWord]
  all_goals first | (rw [Nat.add_assoc]) | rfl
theorem check_eq (j:Stage) (a b:ℕ) :
    (build j a b).check 200=(build j 0 0).check 200:=by
  simp only [build,one,setup,beginRows,calculate,Dense.Op.check,X.set,List.all_cons,Prim.dst]
theorem fuel_eq (j:Stage) (a b:ℕ) :
    (build j a b).fuel=(build j 0 0).fuel:=by
  simp only [build,one,setup,beginRows,calculate,Dense.Op.fuel,List.length_cons]
theorem size_eq (j:Stage) (a b:ℕ) :
    (build j a b).size=(build j 0 0).size:=by
  simp only [build,one,setup,beginRows,calculate,Dense.Op.size,List.length_cons]
theorem certify {j:Stage} (a b f c:ℕ) (h:(build j 0 0).check 200)
    (hf:(build j 0 0).fuel=f) (hc:(build j 0 0).size=c) :
    Fixed (build j a b).ir f 0 c:=by
  rw [← hf,← hc,← fuel_eq j a b,← size_eq j a b]
  exact Dense.Op.valid (p:=build j a b) ((check_eq _ _ _).trans h)
theorem outer_fixed (a b:ℕ):Fixed (build .first a b).ir 5074277896544 0 2200 :=
  certify (j:=.first) a b _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem middle_fixed (a b:ℕ):Fixed (build .middle a b).ir 16200789710 0 1361 :=
  certify (j:=.middle) a b _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
end
end ProjectedRow.Collect
