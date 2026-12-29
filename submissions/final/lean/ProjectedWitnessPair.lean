import RowChannels
import ProjectedFrontSpec
namespace Lvm6.ProjectedWorker.Pairs
open RecursionFast Lvm.X Lvm6.X Lvm6.Hybrid.Decoder.Walk
open Quad.Tasks Quad.Tasks.Inner Quad.Tasks.Inner.Physical
open ProjectedRow.Channels ProjectedOuterRecovery
open Quad.Tasks.OuterSetup.Geometry.EC.Binary
open Dense.Work (half half_xor)
open Lvm (FK)
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
def β:FK:=⟨0xb8c446ceee050a0a⟩
def combine (a:Word):Word :=
  (word β (half a 0).toNat + FK.x * word β (half a 1).toNat).val.toBitVec
theorem eval (n:Nat):SuffixCheckBridge.base (word β n)=word generator n:=by
  have hb:SuffixCheckBridge.base β=generator:=by
    rw [SuffixCheckBridge.base_word,generator_word]
    rfl
  induction n using Nat.binaryRec with
  | zero => rw [word_zero,word_zero,map_zero]
  | bit b n ih =>
    rw [word_bit,word_bit,map_add,map_mul,hb,ih]
    cases b <;> simp
theorem combine_eq (a:Word) :
    Machine.scalar (combine a)=Dense.eval32 (half a 0) + x * Dense.eval32 (half a 1):=by
  have h (v:FK):Machine.scalar v.val.toBitVec=SuffixCheckBridge.base v:=by
    rw [SuffixCheckBridge.base_word,Machine.scalar_eq]
    rfl
  rw [combine,h,map_add,map_mul,SuffixCheckBridge.base_x,eval,eval]
  rfl
theorem xor (a b:Word):combine (a ^^^ b)=combine a ^^^ combine b:=by
  apply Machine.scalar_inj
  rw [Machine.scalar_xor,combine_eq,combine_eq,combine_eq,half_xor,half_xor,
    Dense.eval32_xor,Dense.eval32_xor,mul_add,add_add_add_comm]
theorem raw_ok (a:Word) (v:LeanVM.Parameters.K)
    (lo:Dense.eval32 (half a 0)=embed (Lanes.convert (ProjectedPack.low v)))
    (hi:Dense.eval32 (half a 1)=embed (Lanes.convert (ProjectedPack.high v))) :
    combine a=raw v:=by
  apply Machine.scalar_inj
  rw [combine_eq,lo,hi,raw_eq]
  have he:=congrArg Lanes.whole (ProjectedPack.join_split v)
  rw [ProjectedPack.join,map_add,map_mul,whole_g] at he
  exact he
def src (k i:ℕ):ℕ:=Dense.solutionBase + 48 * i + (k-9)
def dst (k i:ℕ):ℕ:=colB6 + (k*65536+i)
theorem result {M:Mem} {m:ProjectedPack.Message}
    (h:Dense.Result M (pad (Lanes.message m))) (k:ℕ) (hk:k=30∨k=31)
    (i:ℕ) (hi:i < 65536) :
    combine (rd M (src k i))=stW (ProjectedFront.stackOf m) (k*65536+i):=by
  have hkk:k < 64:=by omega
  let u:Fin 64:=⟨k,hkk⟩
  let v:Fin 65536:=⟨i,hi⟩
  have hv:k*65536+i=(ProjectedPack.flat (u,v)).val:=by
    rw [ProjectedPack.flat_val]
    dsimp [u,v];omega
  unfold stW ProjectedFront.stackOf
  conv_rhs => rw [hv,ProjectedPack.stack_at]
  apply raw_ok
  · rcases hk with rfl|rfl
    · have h1:=h 42 v
      have h2:=ProjectedPack.source_coord (fun j => m j v) 15 0
      exact h1.trans (congrArg (fun t => embed (Lanes.convert t)) h2)
    · have h1:=h 44 v
      have h2:=ProjectedPack.source_coord (fun j => m j v) 15 2
      exact h1.trans (congrArg (fun t => embed (Lanes.convert t)) h2)
  · rcases hk with rfl|rfl
    · have h1:=h 43 v
      have h2:=ProjectedPack.source_coord (fun j => m j v) 15 1
      exact h1.trans (congrArg (fun t => embed (Lanes.convert t)) h2)
    · have h1:=h 45 v
      have h2:=ProjectedPack.source_coord (fun j => m j v) 15 3
      exact h1.trans (congrArg (fun t => embed (Lanes.convert t)) h2)
end Lvm6.ProjectedWorker.Pairs
