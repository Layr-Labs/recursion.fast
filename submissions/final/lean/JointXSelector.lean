import JointXTape
import JointXCost
import UnifiedMachine
import Joint
section
namespace Packed674.JointInner.View
open RecursionFast RecursionFast.Keccak Lvm Lvm.X Lvm.T Lvm6 Lvm6.X Lvm6.Inner4Ary
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
def leafHash : XIR :=
  .seq (readAt 212 8) (.seq (readAt 213 9) (.seq (readAt 214 10)
    (.seq (readAt 215 11) (.seq (readAt 216 7) (.seq (.blk kcInitPs)
      (kcRoundsIR rc.toList))))))
def compareIR : XIR :=
  .seq (readAt 80 0) (.seq (readAt 81 1) (.seq (readAt 82 2) (.seq (readAt 83 3)
    (.blk [.op .eq 80 80 128, .op .eq 81 81 129, .op .eq 82 82 130,
      .op .eq 83 83 131, .op .and 80 80 81, .op .and 82 82 83, .op .and 80 80 82]))))
def selector := lift true (.seq leafHash compareIR)
theorem hash_wf : WF leafHash := by
  have h := wf_leafStmtIR 8 7
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2.1⟩
theorem selector_wf : WF selector := by
  apply wf
  exact ⟨hash_wf,by simp +decide [compareIR,readAt,WF,rA]⟩
theorem selector_facts : NoLoopT selector ∧ hasOut selector = false ∧
    sizeIR selector ≤ 11000 ∧ ready (.seq leafHash compareIR) = true := by
  refine ⟨?_,by decide +kernel,by decide +kernel,by decide +kernel⟩
  have loop : ∀ l, NoLoopT (lift true (kcRoundsIR l)) := by
    intro l; induction l <;> simp [kcRoundsIR,kcRoundIR,lift,NoLoopT, *]
  simp [selector,leafHash,compareIR,readAt,lift,read,test,offset,NoLoopT,loop]
theorem selector_out (t : Nat) : outs selector t = 0 := by
  rw [selector,output]
  simp [leafHash,compareIR,readAt,outs,outs_kcRoundsIR]
theorem selector_cost (t : Nat) : Lvm.X.cost selector t ≤ 11000 := by
  have h : (limit selector).valid = true ∧ (limit selector).fixed ≤ 11000 ∧
      (limit selector).slope = 0 := by decide +kernel
  have b := limit_ok _ h.1 t
  rw [h.2.2,zero_mul,add_zero] at b
  exact b.trans h.2.1
def lanes (s : St) := [rd s.M 128,rd s.M 129,rd s.M 130,rd s.M 131]
def request (I : Array Word) := [I.getD 0 0,I.getD 1 0,I.getD 2 0,I.getD 3 0]
theorem hash_sem (I : Array Word) (s : St) (hs : Inv s.M) (h : Digest) (n : Nat)
    (hh : ∀ i < 4, I.getD (8 + i) 0 = (packBytes h.toList).getD i 0)
    (hn : I.getD 7 0 = toWord n) (hn64 : n < 2^64) :
    lanes (semXIR I leafHash s) = packBytes (leafStmt h n).toList := by
  have eq := (leafStmtIR_sem I s hs h n hh hn hn64 (by decide) (by decide)).1
  have no := sem_o I leafHash s (by decide +kernel)
  let outs4 : XIR := .seq (.out 128) (.seq (.out 129) (.seq (.out 130) (.out 131)))
  have split : semXIR I (leafStmtIR 8 7) s = semXIR I outs4 (semXIR I leafHash s) := by
    simp only [leafStmtIR,leafHash,outs4,semXIR_seq]
  rw [split] at eq
  generalize semXIR I leafHash s = z at eq no ⊢
  simp only [outs4,semXIR,Array.toList_push,no,List.append_assoc,List.cons_append,
    List.nil_append,List.append_cancel_left_eq] at eq
  exact eq
theorem compare_sem (I : Array Word) (s : St) (hs : regs ≤ s.M.size) :
    rd (semXIR I compareIR s).M 80 ≠ 0 ↔ request I = lanes s := by
  simp only [regs] at hs
  simp (disch := first | decide | omega | (simp only [size_set]; omega)) only
    [compareIR,readAt,rA,semXIR,runPrims,List.foldl,Prim.run,rd_set_self,rd_set_ne,
     BitVec.toNat_ofNat,Nat.reducePow,Nat.reduceMod,XOp.eval,request,lanes,List.cons.injEq]
  split_ifs <;> simp_all
end Packed674.JointInner.View
end
section
namespace Packed674.Unified.Machine
open RecursionFast Lvm Lvm.X Lvm.T Lvm6 Lvm6.X
open Packed674.JointInner.View (request tape_prefix)
set_option autoImplicit false
set_option maxHeartbeats 1500000
theorem on_tape (c : Digest) (π : Proof) (L : Log) (s : St) (hs : Inv s.M)
    (h : Header) (read : parse π = some h) :
    rd (semXIR (extractorInput c π L).toArray selectA s).M 80 ≠ 0 ↔ c = h.A := by
  unfold parse at read
  split_ifs at read with bad
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at bad
  cases Option.some.inj read
  have sz : 8 + 32 ≤ π.size := by omega
  have req : request (extractorInput c π L).toArray = packBytes c.toList := by
    change (List.range 4).map (fun i => (extractorInput c π L).toArray.getD i 0) = _
    refine List.ext_getElem (by rw [List.length_map,List.length_range,packBytes_digest_length]) ?_
    intro i hi hj
    rw [List.getElem_map,List.getElem_range,getD_toArray,tape_prefix _ _ _ _ (by
      rw [packBytes_digest_length] at hj; exact hj),List.getD_eq_getElem _ _ hj]
  have digest : rdD (π.data.toList.take π.size) 8 = readDigestAt π 8 := by
    apply Vector.ext
    intro i hi
    simp only [rdD,FS.dg,readDigestAt,Vector.getElem_ofFn,getD_drop']
    rw [getD_take' _ (by omega)]
    simp [Array.getD_eq_getD_getElem?,List.getD_eq_getElem?_getD]
  have pair : (List.range 4).map (fun i => (extractorInput c π L).toArray.getD (6+i) 0) =
      packBytes (readDigestAt π 8).toList := by
    refine List.ext_getElem (by rw [List.length_map,List.length_range,packBytes_digest_length]) ?_
    intro i hi hj
    have d := tape_digest (c := c) (π := π) (L := L) (o := 8) (by decide) sz le_rfl
      (i := i) (by simp at hi; exact hi)
    rw [digest,List.getD_eq_getElem _ _ hj] at d
    rw [List.getElem_map,List.getElem_range]
    exact d
  rw [select_sem _ _ hs.1]
  change request (extractorInput c π L).toArray = (List.range 4).map (fun i => (extractorInput c π L).toArray.getD (6+i) 0)
    ↔ c = readDigestAt π 8
  rw [req,pair]
  exact ⟨packBytes_digest_inj,fun e => e ▸ rfl⟩
end Packed674.Unified.Machine
end
