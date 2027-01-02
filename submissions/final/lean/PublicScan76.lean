import SingleSlots76
import OpeningTrace76Keys
namespace Lvm6.Balanced.PublicScan
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.CompactB Lvm6.X
set_option autoImplicit false
set_option maxHeartbeats 140000
set_option maxRecDepth 10000
export JointScan (checkLevel address source base slot point request readGroup put readGroup_static put_static wf_put fetch
  start skip skip_static start_static readGroup_log wide_put_sem wide_slot_bounds skip_sem start_sem count_sem
  update enter missing lookup fold_lookup initial initial_spec)
def groups (l : Nat) := if l = 0 then 5242880 else if l = 1 then 2293760 else 1048576
def inRange (l : Nat) : List Prim :=
  [.const 219 (toWord (groups l)), .op .ltu 219 212 219]
def deposit (l : Nat) : XIR :=
  .ite 218 (.blk []) (.seq (.blk (inRange l)) (.ite 219 (put l 5) (.blk [])))
def visit (l : Nat) : XIR := .seq (readGroup l) (deposit l)
theorem visit_static (l : Nat) : WF (visit l) ∧ NoLoopT (visit l) ∧
    sizeIR (visit l) = 133 ∧ hasOut (visit l) = false ∧ ∀ t, cost (visit l) t = 126 := by
  obtain ⟨hw,_,hn,hz,hc⟩ := readGroup_static l
  obtain ⟨hN,hZ,hO,hC⟩ := put_static l
  have hh : hasOut (readGroup l) = false := by simp [readGroup,fetch,hasOut]
  simp [visit,deposit,WF,NoLoopT,hasOut,sizeIR,cost,blkSteps,hw,hn,hz,hc,hN,hZ,hO,hC,hh,
    wf_put,inRange,Prim.dst]
theorem groups_le (l : Nat) : groups l ≤ 5898240 := by unfold groups; split_ifs <;> decide
def step (l : Nat) := XIR.seq (visit l) (skip 5)
def scan (l : Nat) := XIR.seq start (.loopT 207 206 ⟨0,1,5⟩ (step l))
theorem untouched (l : Nat) (i : Nat) (hi : 205 ≤ i) (hj : i < 210) :
    ¬ Writes (visit l) i := by
  simp [visit,readGroup,fetch,checkLevel,deposit,inRange,put,address,Writes,cTmp,Prim.dst]
  omega
theorem step_static (l : Nat) : WF (step l) ∧ NoLoopT (step l) ∧
    ¬ Writes (step l) 207 ∧ hasOut (step l) = false ∧ sizeIR (step l) = 155 ∧
    ∀ t, cost (step l) t = 148 := by
  obtain ⟨hw,_,hn,hx,ho,hz,hc⟩ := skip_static 5
  obtain ⟨vw,vn,vz,vo,vc⟩ := visit_static l
  simp [step,WF,NoLoopT,Writes,hasOut,sizeIR,cost,hw,hn,hx,ho,hz,hc,vw,vn,vz,vo,vc,
    untouched l 207 (by decide) (by decide)]
theorem scan_static (l : Nat) : WF (scan l) ∧ hasOut (scan l) = false ∧
    sizeIR (scan l) = 188 ∧ ∀ t, cost (scan l) t = 31 + (t/5)*151 := by
  obtain ⟨hw,_,_,ho,hz,hc⟩ := start_static
  obtain ⟨vw,_,vx,vo,vz,vc⟩ := step_static l
  simp [scan,WF,hasOut,sizeIR,cost,Aff.eval,regs,cTmp,hw,ho,hz,hc,vw,vx,vo,vz,vc]
  omega
private theorem bounded_loop (I : Array Word) (t : Nat) (s : St) (a b : XIR)
    (ha : NoLoopT a) (hb : NoLoopT b)
    (hc : (rd (entryT 207 206 (semXIR I a s).M) 207).toNat ≤ t / 5) :
    BoundsOk I t (.seq a (.loopT 207 206 ⟨0,1,5⟩ b)) s := by
  have fixed (x : XIR) (hx : NoLoopT x) (v : St) : BoundsOk I t x v := boundsOk_of_noLoopT' hx v
  rw [BoundsOk,BoundsOk]
  exact ⟨fixed a ha s, by simpa [Aff.eval] using hc, fun _ _ => fixed b hb _⟩
theorem scan_bounds (c : Digest) (p : Proof) (log : Log) (s : St) (hs : Inv s.M)
    (hp : p.size < 2^64) (ht : (extractorInput c p log).length ≤ 2^64) (l : Nat) :
    BoundsOk (extractorInput c p log).toArray (extractorInput c p log).length (scan l) s := by
  obtain ⟨hc,hl⟩ := count_sem c p log s hs hp ht
  exact bounded_loop _ _ s start (step l) start_static.2.2.1 (step_static l).2.1
    (le_trans (le_of_eq hc) hl)
end Lvm6.Balanced.PublicScan
namespace Packed674.Opening76Domain
open Lvm.X Lvm6.Balanced.PublicScan
theorem scans (t : Nat) :
    sizeIR (scan 0) + sizeIR (scan 1) + sizeIR (scan 2) = 564 ∧
    cost (scan 0) t + cost (scan 1) t + cost (scan 2) t ≤ 93 + 91*t := by
  obtain ⟨_,_,a,b⟩ := scan_static 0
  obtain ⟨_,_,c,d⟩ := scan_static 1
  obtain ⟨_,_,e,f⟩ := scan_static 2
  rw [a,c,e,b,d,f]
  omega
end Packed674.Opening76Domain
