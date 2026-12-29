import ProjectedDirect
import ProjectedWitnessPair
import LogWords
namespace ProjectedRow.LogWords
open RecursionFast Lvm.X Lvm6.X Lvm6.Hybrid Lvm6.Hybrid.Decoder.Walk
open Quad.Tasks Quad.Tasks.Inner Quad.Tasks.Inner.Physical
open Lvm6.ProjectedWorker ProjectedRow.Channels
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
def cropExec (a:Word):Word:=Pairs.combine (Lut.direct 0 a)
theorem crop_component (v:LeanVM.Parameters.K) :
    raw (Lvm6.ProjectedPack.low v).val=Pairs.combine (Lut.component 0 (raw v)):=by
  apply Machine.scalar_inj
  obtain ⟨ha,hb⟩:=Dense.Work.half_low (Lut.component 0 (raw v)) (Lut.encode32_lt _)
  rw [Pairs.combine_eq,ha,hb]
  have hz:Dense.eval32 0=0:=by simp [Dense.eval32,OuterSetup.Geometry.EC.Binary.word_zero]
  rw [hz,mul_zero,add_zero,Lut.component,Lut.eval32_encode,(split_wide v).1,raw_eq]
  rfl
theorem crop_basis (n:ℕ) (hn:n < 64) :
    crop (toWord (2^n))=cropExec (toWord (2^n)):=by
  rw [cropExec,← Lut.component_direct 0 (by decide) n hn]
  exact crop_component (Lvm.FK.toBF64 ⟨UInt64.ofBitVec (toWord (2^n))⟩)
theorem table_crop (d a:ℕ):Lut.table crop d a=Lut.table cropExec d a:=by
  suffices h : ∀ n≤64,Lut.partials crop d a n=Lut.partials cropExec d a n from h 64 le_rfl
  intro n hn
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Lut.partials,Lut.partials,ih (by omega),Lut.bit,Lut.bit,crop_basis n hn]
end ProjectedRow.LogWords
