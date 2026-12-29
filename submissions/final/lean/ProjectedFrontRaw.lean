import ProjectedFrontOutput
import PackedRun
namespace Lvm6.ProjectedFront.Tape
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters
open Lvm6.CompactB Lvm.Replay
open Multiproof.SmallCaps (canonicalBase streamWords storedLeft physicalWord)
set_option maxRecDepth 16384
set_option maxHeartbeats 900000
open ProjectedParser (Parsed Event limb64)
open ProjectedLedger (Stage)
open Lvm6.Hybrid.Decoder (Fixed)
theorem noLoop_bounds (I:Array Word) (t:ℕ) : ∀ (p:XIR) (s:St),NoLoopT p→BoundsOk I t p s
  | .seq p q,s,h => ⟨noLoop_bounds I t p s h.1,noLoop_bounds I t q _ h.2⟩
  | .ite _ p q,s,h => by
      rw [BoundsOk]
      split
      · exact noLoop_bounds I t q s h.2
      · exact noLoop_bounds I t p s h.1
  | .loopK _ _ _ p,_,h => fun _ _ => noLoop_bounds I t p _ h
  | .loopT ..,_,h => False.elim h
  | .blk _,_,_ => trivial
  | .input ..,_,_ => trivial
  | .load ..,_,_ => trivial
  | .store ..,_,_ => trivial
  | .out ..,_,_ => trivial
theorem fixed_node:Fixed node (cost node 0) (outs node 0) (sizeIR node) :=
  ⟨wf_node,fun I t s => noLoop_bounds I t node s noLoop_node,
    Multiproof.SmallCaps.noLoop_cost _ noLoop_node,
    Multiproof.SmallCaps.noLoop_outs _ noLoop_node,rfl⟩
def rawBase:Stage→ℕ
  | .outer => 2^32 + 2^20
  | .middle => 2^32 + 2^20 + 128
def rawAddr (a:Stage) (i:Fin 4):ℕ:=rawBase a + 2*i.val
def eventAt (es:List Event) (j:ℕ):Event :=
  es.getD j ⟨.packing,[],0,default,default,default,[]⟩
def foldDigest (es:List Event) (i:ℕ):Digest :=
  (eventAt es (if i < 2 then 1+2*i else 2+2*i)).draw
def rawDigest (q:Parsed) (a:Stage) (i:Fin 4):Digest :=
  match a with
  | .outer => foldDigest q.outer.tail i.val
  | .middle => foldDigest q.middle i.val
def rawStart (_i:Fin 4):ℕ:=1
def RawSlots (q:Parsed) (a:Stage) (M:Mem):Prop :=
  ∀ i:Fin 4,rd M (rawAddr a i)=toWord (limb64 (rawDigest q a i) (rawStart i)) ∧
    rd M (rawAddr a i + 1)=toWord (limb64 (rawDigest q a i) (rawStart i+1))
end Lvm6.ProjectedFront.Tape
