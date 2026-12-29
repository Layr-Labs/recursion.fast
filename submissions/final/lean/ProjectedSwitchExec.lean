import ProjectedSwitchClose
import ProjectedFront
namespace Lvm6.ProjectedRun
open LeanVM.Parameters Finset RecursionFast
open ProjectedLedger ProjectedParser ProjectedMatrix ProjectedMatrix.Puncture
open ProjectedTerminal (fromProjected readProjected fromProjected_eq)
open Lvm (FE2 FK)
open Lvm.FS (Bytes)
open Lvm6.V (FClaim fe2OfAns)
open ProjectedSwitch (Outer Middle)
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
structure Config where
  outer:Fin (2^22)→List Digest→Fin 65536→FE2
  middle:Fin (2^21)→List Digest→Fin 4096→FE2
structure Aligned (c:Config) (outerTape:Fin (2^22)→Fin 3→Digest)
    (middleTape:Fin (2^21)→Digest) (R:Outer) (r:Middle):Prop where
  outer : ∀ j i,FE2.toE2 (c.outer j (List.ofFn (outerTape j)) i)=ProjectedSwitch.opening R j i
  middle : ∀ j i,FE2.toE2 (c.middle j [middleTape j] i)=ProjectedSwitch.coefs r j i
variable {b m:ℕ} {α:Type}
-- Materialize large vectors only where they are consumed repeatedly.
@[inline] def store (v:Fin b→α):Fin b→α := v
theorem store_id (v:Fin b→α):store v=v:=rfl
@[noinline] def capture (v:Fin b→α):Vector α b := Vector.ofFn v
theorem capture_eq (v:Fin b→α) : (capture v).get=v:=by
  funext i
  simp [capture,Vector.get]
  rfl
def total (v:Fin b→FE2):=(List.ofFn v).sum
theorem total_eq (v:Fin b→FE2) :
    FE2.toE2 (total v) = ∑ i,FE2.toE2 (v i):=by
  change FE2.ringEquivE2 (List.ofFn v).sum=_
  rw [map_list_sum,List.map_ofFn,List.sum_ofFn]
  rfl
def product (v:Fin b→FE2):=(List.ofFn v).prod
theorem product_eq (v:Fin b→FE2) :
    FE2.toE2 (product v) = ∏ i,FE2.toE2 (v i):=by
  change FE2.ringEquivE2 (List.ofFn v).prod=_
  rw [map_list_prod,List.map_ofFn,List.prod_ofFn]
  rfl
def direct (d:Digest):=fromProjected (ProjectedTerminal.carryPair d)
def expand (d:Digest):=fromProjected (fe2OfAns d)
theorem direct_eq (d:Digest):FE2.toE2 (direct d)=ProjectedCoins.scalarValue d:=by
  rw [direct,fromProjected_eq,ProjectedTerminal.carryPair_eq]
  rfl
theorem expand_eq (d:Digest):FE2.toE2 (expand d)=ProjectedCoins.expansion d:=by
  rw [expand,fromProjected_eq]
  change ProjectedCoins.basis (FE2.toE2 (fe2OfAns d))=_
  rw [← Lvm6.V.e2OfE_chal]
  rfl
def wire (x:FE2):FE2:=⟨x.re,FK.x*x.im⟩
theorem wire_eq (x:FE2):wire x=ProjectedSwitch.Last.toWire (FE2.toE2 x):=by
  simp only [wire,ProjectedSwitch.Last.toWire,FE2.toE2]
  rw [show g=FK.toBF64 FK.x from rfl,← FK.toBF64_mul]
  rfl
def read (bs:Bytes) (i:ℕ):FE2 :=
  let v:=word8 bs (16*i)
  let w:=word8 bs (16*i+8)
  fromProjected ⟨FK.ofBytes v,FK.ofBytes w⟩
theorem read_eq (bs:Bytes) (i:Fin 16) :
    FE2.toE2 (read bs i.val)=ProjectedSwitch.Last.decode bs i:=by
  rw [read,fromProjected_eq]
  rfl
end Lvm6.ProjectedRun
