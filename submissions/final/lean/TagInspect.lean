import PackedBundle0339

/- Recover the tape address of the last polynomial. The token on the proof tape
   is the existing full answer to the 32+2112 byte commitment query. -/
namespace Packed674.Machine.PolyLog
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced Lvm6.CombinedCert
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7000

def ticketWord : Nat := (highOffset 2 + 1024) / 8 + 5

def checkLength : XIR :=
  .seq (.input 210 209) (.blk [.const 212 (toWord 2144), .op .xor 212 210 212])

def lane (i : Nat) : XIR :=
  .seq (.blk [.const 210 (toWord (269+i)), .op .add 210 209 210])
    (.seq (.input 210 210) (.seq (readAt 211 (ticketWord+i))
      (.blk [.op .xor 210 210 211, .op .or 212 212 210])))

def check : Nat → XIR
  | 0 => checkLength
  | n+1 => .seq (check n) (lane n)

def saveAddr : XIR :=
  .ite 212 (.blk []) (.blk [.const 221 (toWord 5), .op .add 221 209 221])

def visit : XIR := .seq (check 4) saveAddr

theorem visit_static : WF visit ∧ Lo visit ∧ NoLoopT visit ∧
    ¬ Writes visit 207 ∧ ¬ Writes visit 209 ∧ hasOut visit = false ∧
    sizeIR visit = 67 ∧ ∀ t, cost visit t = 66 := by
  simp [visit,check,checkLength,lane,saveAddr,readAt,WF,Lo,NoLoopT,Writes,hasOut,
    sizeIR,cost,blkSteps,Prim.dst,regs,rA]

def pass (I : Array Word) (p n : Nat) : Prop :=
  I.getD (toWord p).toNat 0 = toWord 2144 ∧
  ∀ i < n, I.getD (toWord (p+(269+i))).toNat 0 = I.getD (ticketWord+i) 0

theorem check_static (n : Nat) : WF (check n) ∧
    ¬ Writes (check n) 209 ∧ ¬ Writes (check n) 221 := by
  induction n with
  | zero => simp [check,checkLength,WF,Writes,Prim.dst]
  | succ n ih =>
    simp [check,lane,readAt,WF,Writes,Prim.dst,rA,ih.1,ih.2.1,ih.2.2]

theorem lane_sem (I : Array Word) (s : St) (hs : regs ≤ s.M.size)
    {p : Nat} (hp : rd s.M 209 = toWord p) {i : Nat} (hi : i < 4) :
    rd (semXIR I (lane i) s).M 212 = 0 ↔ rd s.M 212 = 0 ∧
      I.getD (toWord (p+(269+i))).toNat 0 = I.getD (ticketWord+i) 0 := by
  let a : List Prim := [.const 210 (toWord (269+i)), .op .add 210 209 210]
  let u := semXIR I (.blk a) s
  let v := semXIR I (.input 210 210) u
  have hu : regs ≤ u.M.size := by unfold u; rw [size_sem]; exact hs
  have hv : regs ≤ v.M.size := by unfold v; rw [size_sem]; exact hu
  have hv' : rd v.M = upd (rd u.M) 210 (I.getD (rd u.M 210).toNat 0) := by
    change rd (Prim.run u.M (.const 210 (I.getD (rd u.M 210).toNat 0))) = _
    exact rd_run_kcStep u.M (.const 210 (I.getD (rd u.M 210).toNat 0)) (by simp [Prim.dst]; unfold regs at hu; omega)
  have ha : ticketWord+i < 2^64 := by
    have : ticketWord = 2189 := by decide
    omega
  obtain ⟨e,_,z⟩ := kc_readAt I v hv (d := 211) (by decide) ha
  rw [lane,semXIR_seq,semXIR_seq,semXIR_seq,kc_blk_rd (by simp [Prim.dst]) I _ z,e,hv']
  unfold u
  rw [kc_blk_rd (by simp [a,Prim.dst]) I s hs]
  simp [a,kcEval,kcStep,upd,rA,XOp.eval,BitVec.or_eq_zero_iff,BitVec.xor_eq_zero_iff,hp,toWord_add]

theorem check_sem (I : Array Word) (s : St) (hs : Inv s.M) {p : Nat}
    (hp : rd s.M 209 = toWord p) {n : Nat} (hn : n ≤ 4) :
    rd (semXIR I (check n) s).M 212 = 0 ↔ pass I p n := by
  induction n with
  | zero =>
    let u := semXIR I (.input 210 209) s
    have hu : regs ≤ u.M.size := by unfold u; rw [size_sem]; exact hs.1
    have he : rd u.M = upd (rd s.M) 210 (I.getD (toWord p).toNat 0) := by
      rw [← hp]
      change rd (Prim.run s.M (.const 210 (I.getD (rd s.M 209).toNat 0))) = _
      exact rd_run_kcStep s.M (.const 210 (I.getD (rd s.M 209).toNat 0)) (by simp [Prim.dst]; exact lt_of_lt_of_le (by decide : 210 < regs) hs.1)
    rw [check,checkLength,semXIR_seq,kc_blk_rd (by simp [Prim.dst]) I _ hu,he]
    simp [pass,kcEval,kcStep,upd,XOp.eval,BitVec.xor_eq_zero_iff]
  | succ i ih =>
    obtain ⟨wf,nw,_⟩ := check_static i
    have e := (frame I _ s wf hs 209 (by decide) nw).trans hp
    rw [check,semXIR_seq,lane_sem I _ (inv_sem I wf hs).1 e hn,ih (by omega)]
    simp only [pass,Nat.forall_lt_succ_right,and_assoc]

theorem visit_sem (I : Array Word) (s : St) (hs : Inv s.M)
    {p : Nat} (hp : rd s.M 209 = toWord p) :
    let t := semXIR I visit s
    (pass I p 4 → rd t.M 221 = toWord (p+5)) ∧ (¬ pass I p 4 → rd t.M 221 = rd s.M 221) := by
  let u := semXIR I (check 4) s
  obtain ⟨wf,nw,nx⟩ := check_static 4
  have e := (frame I _ s wf hs 209 (by decide) nw).trans hp
  have z := (inv_sem I wf hs).1
  have h := check_sem I s hs hp (n := 4) le_rfl
  dsimp only [visit,saveAddr,semXIR_seq]
  rw [semXIR]
  constructor
  · intro ok
    rw [ite_eq_left (h.mpr ok),kc_blk_rd (by simp [Prim.dst]) I _ z]
    simp [kcEval,kcStep,upd,XOp.eval,e,toWord_add]
  · intro no
    rw [ite_eq_right (mt h.mp no)]
    have fr := frame I (check 4) s wf hs 221 (by decide) nx
    have nop (w : St) : semXIR I (.blk []) w = w := rfl
    rw [nop]
    exact fr

end Packed674.Machine.PolyLog
