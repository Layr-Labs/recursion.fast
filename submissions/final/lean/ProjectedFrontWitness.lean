import ProjectedFrontRecovery
import ProjectedDispatch
import FourCheckpointChild
import Lvm6NodeChild
namespace Lvm6.ProjectedFront
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word Opening
open Lvm6.V ProjectedParser ProjectedTranscript
open ProjectedParser.Bound (success)
set_option maxHeartbeats 900000
set_option maxRecDepth 16384
open Walk
open ProjectedPack (Message)
open ProjectedWorker (projection shape)
open Subfield32.Snd (ok₂ hdrB_of_ok)
open Lvm.T (accV)
noncomputable section
theorem first_slots:frontSlots.take 2=[(216173015878495315,65),(1,65)]:=by
  decide +kernel
theorem node_mode (packet:Proof):u64At (header (expanded packet)) 8=1:=by
  have hf:=List.take_append_drop 2 frontSlots
  rw [first_slots] at hf
  rw [Node.u64At_le8]
  change Q.le8 (bl ((expanded packet).extract 0 (0+824))) 8=1
  rw [bl_extract',List.drop_zero,expanded,bl_toQ,logicalFront,←hf]
  have hu : ∀ tail:List (ℕ × ℕ),
      Q.le8 ((([(216173015878495315,65),(1,65)] ++ tail).flatMap
        (fun s => Lvm.FS.qb (CompactB.inflateWord packet s))).take 824) 8=1:=by
    intro tail
    let xs:=tail.flatMap fun s => Lvm.FS.qb (CompactB.inflateWord packet s)
    have hv : ∀ a:Bytes,
        Q.le8 ((Lvm.FS.qb (CompactB.putLE64 216173015878495315) ++
          (Lvm.FS.qb (CompactB.putLE64 1) ++ a)).take 824) 8=1:=by
      intro a
      have hw:Lvm.FS.qb (CompactB.putLE64 216173015878495315)=Cert.magicB:=by decide +kernel
      have hw':Lvm.FS.qb (CompactB.putLE64 1)=[1,0,0,0,0,0,0,0]:=by decide +kernel
      rw [hw,hw']
      let front:=Cert.magicB ++ [1,0,0,0,0,0,0,0]
      have hlen:front.length=16:=rfl
      rw [← List.append_assoc]
      change Q.le8 ((front ++ a).take 824) 8=1
      have he:Q.le8 front 8=1:=by unfold front; decide +kernel
      refine Eq.trans ?_ he
      unfold Q.le8
      apply congrArg List.sum
      apply List.map_congr_left
      intro i hi
      have hi':=List.mem_range.mp hi
      simp only [List.getD_eq_getElem?_getD,List.getElem?_take,ite_eq_left (by omega:8+i<824),
        List.getElem?_append_left (by omega:8+i<front.length)]
    exact hv xs
  exact hu _
variable {L:Log} {packet:Proof} {z:Input} {vk c:Digest}
theorem Verified.node_header (hv:Verified L vk c packet z) :
    ok₂ vk c (bl (header (expanded packet)))=true:=by
  let b:=header (expanded packet)
  have hb:ByteArray.mk (bl b).toArray=b:=ba_ext (by rw [bl_mk])
  unfold ok₂
  rw [hb,Bool.and_eq_true]
  exact ⟨beq_iff_eq.mpr (node_mode packet),hv.front.headerOk⟩
def witness (packet:Proof) (m:Message):Wit :=
  XB.witOfB (view (expanded packet)) (stackOf m)
theorem Verified.relation (hv:Verified L vk c packet z) {m:Message} {y:E}
    (he:eligible (view (expanded packet)) y m) :
    Rel (accV projection vk) c (witness packet m):=by
  have hB:staticOk6 base6=true:=(Bool.and_eq_true_iff.mp hv.front.flag).1
  obtain ⟨hb,hc,hvk,_⟩:=hdrB_of_ok hv.node_header
  exact KBB.Four.node hB shape vk c hc hvk hb he.1 he.2
end
end Lvm6.ProjectedFront
