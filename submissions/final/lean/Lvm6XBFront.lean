import Lvm6XBDesc
import Lvm6UnionBExt
import Lvm6FormatP17B
set_option autoImplicit false
namespace Lvm6.XB
open RecursionFast Lvm Lvm.X Lvm.FS Lvm.T Lvm6.FD
open Lvm6.X
def msgsB:List (ℕ × ℕ):=seedMsg6 P17B :: msgsAux (levsB P17B) (sched6B P17B) (hdrLen P17B) 0
def msgB (p:ℕ):ℕ × ℕ:=msgsB.getD (p - 1) (0,0)
def nChB:ℕ:=msgsB.length + 1
def msgOkB (m:ℕ × ℕ):Bool:=m.1 % 8 == 0 && m.2 % 8 == 0 && m.1 + m.2≤pzB && 32 + m.2≤queryCap
def tabEntB (p:ℕ):List Word :=
  if p=0 then [toWord 7,0,0,0] else [toWord (32 + (msgB p).2),toWord (5 + (msgB p).1 / 8),0,0]
def tabB:List Word:=(List.range (nChB + 1)).flatMap tabEntB
def PzBEq:Prop:=pzB=piLenOfB P17B
theorem chainOKB:msgsB.all msgOkB=true∧nChB=562∧pzB < 2 ^ 32:=by
  refine ⟨?_,?_,by decide⟩
  · unfold msgsB msgOkB; decide +kernel
  · unfold nChB msgsB; decide +kernel
theorem tabB_length:tabB.length=4 * (nChB + 1):=by
  have h : ∀ n:ℕ,((List.range n).flatMap tabEntB).length=4 * n:=fun n => by
    rw [List.length_flatMap]
    have e : ∀ p,(tabEntB p).length=4:=fun p => by unfold tabEntB; split <;> rfl
    simp only [e,List.map_const',List.length_range,List.sum_replicate,smul_eq_mul]
    ring
  exact h _
def occB:ℕ→ℕ
  | 0 => 43
  | 1 => 32
  | _ => 32
def zpB:ℕ→ℕ
  | 0 => 21
  | _ => 0
def capWB:ℕ→ℕ
  | 0 => 110
  | 1 => 851
  | _ => 4957
def htB:ℕ→ℕ
  | 0 => 23
  | 1 => 22
  | _ => 22
def lvB:ℕ→ℕ
  | _ => 0
def wBB:ℕ→ℕ
  | 0 => 134217728
  | 1 => 2080374784
  | _ => 2617245696
def bXB:ℕ:=3154116608
theorem htB_le (i:ℕ):htB i≤25:=by unfold htB; split <;> omega
theorem lvB_le_htB (i:ℕ):lvB i≤htB i:=by
  simp [lvB]
def pLB:ℕ:=8978
theorem pLB_eq:pLB=posL pzB:=rfl
def tPB (i:ℕ):ℕ:=((levsB P17B).getD i default).t
theorem frontDB :
    msgsB.drop 1=msgsOp (V.capOfL (levsB P17B)) (V.occL (levsB P17B)) tPB [] (V.widths (sched6B P17B))
      (hdrLen P17B) 0 (opsOf (levsB P17B) (sched6B P17B)) ∧
    contigOp (V.capOfL (levsB P17B)) [] (V.widths (sched6B P17B)) 0 (opsOf (levsB P17B) (sched6B P17B))=true ∧
    capsOp (V.capOfL (levsB P17B)) (V.occL (levsB P17B)) tPB [] (V.widths (sched6B P17B)) (hdrLen P17B)
      (opsOf (levsB P17B) (sched6B P17B))=(List.range 3).map (fun i => (htB i,zpB i + occB i,8 * (capWB i - 5))) ∧
    (List.range 3).all (fun i => V.capOfL (levsB P17B) (htB i) (zpB i + occB i) == lvB i &&
      V.occL (levsB P17B) (htB i) (zpB i + occB i) == occB i && 5≤capWB i)=true:=by
  unfold msgsB
  decide +kernel
theorem occB_le (i:ℕ):occB i≤64:=by unfold occB; split <;> omega
theorem rowsB_layout:regs≤wBB 0∧(∀ i < 2,wBB i + occB i * 2 ^ htB i≤wBB (i + 1)) ∧
    wBB 2 + occB 2 * 2 ^ htB 2≤bXB:=by
  refine ⟨by decide,fun i hi => ?_,by decide⟩
  interval_cases i <;> decide
theorem sizeIR_descX6D:sizeIR (descX6 (LvD FDep) finX)≤200000:=by decide +kernel
end Lvm6.XB
