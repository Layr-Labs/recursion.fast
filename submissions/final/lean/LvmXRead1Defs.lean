import LvmXRead2
-- lvm2 X-REC2 (helper DEC): the column reads of `C_rec`'s level-1 word (tree height 12, 48-word leaves,
-- cap level 7). Adapted from this entry's `LvmXReadDefs.lean` (v1's reads at (15, 64, 7): `xLeafBytes`,
-- `readRow`, `readWd`, `crRd`, `crCapPs`, `crCopy`, `crPos`, `readIR`, their WF/cost); the walk's
-- pieces (`xDescend`, `xFindA`, `crNode`, `crLeaf`, `crCopyBody`, `lookIR4`) are v1's, unchanged.

namespace Lvm.X
open RecursionFast
def xLeafBytes1 (L:Log) (cap:List Digest) (p:ℕ):Option (List UInt8) :=
  (cap[p % 2 ^ 12 / 2 ^ (12 - 7)]?).bind fun v =>
    (xDescend L (12 - 7) v (p % 2 ^ 12)).bind fun d => (xFindA L d).map fun e => xQb e.1
def readRow1 (L:Log) (cap:List Digest) (p:ℕ):List BF64 :=
  xRowOf decLE 48 ((xLeafBytes1 L cap p).getD [])
@[simp] theorem readRow1_length (L:Log) (cap:List Digest) (p:ℕ) :
    (readRow1 L cap p).length=48:=by
  simp only [readRow1,xRowOf,List.length_map,List.length_range]
def cr1CapPs (capW:ℕ):List Prim :=
  [.const crK 5,.op .shr crB crP crK,.const crK 2,.op .shl crB crB crK,
   .const crK (toWord capW),.op .add crTA crB crK]
def cr1Copy:XIR :=
  .seq (.blk [.op .add crTA crX cOne,.const cr8 0,.const crNw (toWord 48)])
    (.loopK crCw crNw (toWord 48) crCopyBody)
def cr1Pos (bX pL capW:ℕ):XIR :=
  .seq (.seq (.blk (cr1CapPs capW)) crLd4) (.seq (.blk [.const crOk 1,.const crNH (toWord 5)])
    (.seq (.loopK crHc crNH (toWord 5) (crNode bX pL)) (.seq (crLeaf bX pL) (.seq cr1Copy
      (.blk [.op .add crP crP cOne])))))
def read1IR (bX pL capW wB:ℕ):XIR :=
  .seq (.blk [.const crP 0,.const crWA (toWord wB),.const crNp (toWord (2 ^ 12))])
    (.loopK crCp crNp (toWord (2 ^ 12)) (cr1Pos bX pL capW))
theorem wf_read1IR (bX pL capW wB:ℕ):WF (read1IR bX pL capW wB):=by
  have h1:=cr_wf_look bX pL
  have h2 : ¬ Writes (lookIR4 bX pL) 130:=cr_look_nw bX pL (by omega)
  have h3 : ¬ Writes (lookIR4 bX pL) 119:=cr_look_nw bX pL (by omega)
  simp +decide only [read1IR,crP,BitVec.ofNat_eq_ofNat,crWA,crNp,Nat.reducePow,crCp,cr1Pos,cr1CapPs,crK,crB,crTA,crLd4,rQ0,rQ1,rQ2,rQ3,crOk,crNH,crHc,crNode,crGet,crAd,crX,crQn,crChkPs,crChildPs,crLeaf,crQe,cr1Copy,cr8,crNw,crCw,crCopyBody,crV,crMk,WF,List.mem_cons,List.not_mem_nil,or_false,Prim.dst,forall_eq_or_imp,Nat.reduceLeDiff,forall_eq,and_self,Writes,exists_eq_or_imp,Nat.reduceEqDiff,↓existsAndEq,and_false,or_self,h2,not_false_eq_true,h3,h1]
theorem noLoopT_read1IR (bX pL capW wB:ℕ):NoLoopT (read1IR bX pL capW wB):=by
  simp only [read1IR,BitVec.ofNat_eq_ofNat,Nat.reducePow,cr1Pos,crLd4,crNode,lookIR4,readAt,bsBody4,ansLtIR,aposIR,cmpTWord,foundIR4,eqTWord,crGet,crLeaf,cr1Copy,crCopyBody,NoLoopT,and_self]
theorem outs_read1IR (bX pL capW wB t:ℕ):outs (read1IR bX pL capW wB) t=0:=by
  simp only [read1IR,BitVec.ofNat_eq_ofNat,Nat.reducePow,cr1Pos,crLd4,crNode,lookIR4,readAt,bsBody4,ansLtIR,aposIR,cmpTWord,foundIR4,eqTWord,crGet,crLeaf,cr1Copy,crCopyBody,outs,add_zero,BitVec.toNat_ofNat,Nat.reduceMod,max_self,mul_zero]
theorem cost_cr1Pos (bX pL capW t:ℕ):cost (cr1Pos bX pL capW) t=40416:=by
  have a1:(toWord 5).toNat=5:=toNat_toWord (by norm_num)
  have a2:(toWord 48).toNat=48:=toNat_toWord (by norm_num)
  simp only [cr1Pos,cr1CapPs,crLd4,crNode,crGet,crChkPs,crChildPs,crLeaf,cr1Copy,
    crCopyBody,cost,cr_cost_look,blkSteps,List.length_cons,List.length_nil,a1,a2]
  norm_num
theorem cost_read1IR (bX pL capW wB t:ℕ) :
    cost (read1IR bX pL capW wB) t=14 + 2 ^ 12 * (cost (cr1Pos bX pL capW) t + 3) ∧
    cost (read1IR bX pL capW wB) t=165556238:=by
  have a1:(toWord (2 ^ 12)).toNat=2 ^ 12:=toNat_toWord (by norm_num)
  have e:cost (read1IR bX pL capW wB) t=14 + 2 ^ 12 * (cost (cr1Pos bX pL capW) t + 3):=by
    simp only [read1IR,cost,blkSteps,List.length_cons,List.length_nil,a1]
    norm_num; omega
  exact ⟨e,by rw [e,cost_cr1Pos]; norm_num⟩
theorem cost_read1IR_le (bX pL capW wB t:ℕ):cost (read1IR bX pL capW wB) t≤2 ^ 28:=by
  rw [(cost_read1IR bX pL capW wB t).2]; norm_num
end Lvm.X
