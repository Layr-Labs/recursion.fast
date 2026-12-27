import TagInspect

/- From word 221, copy the polynomial after the preceding transcript digest.
   The source and destination are disjoint address spaces. -/
namespace Packed674.Machine.PolyLog
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced Lvm6.CombinedCert
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7000

def addr (i : Nat) : List Prim :=
  [.const 222 (toWord i), .op .add 222 221 222, .const 223 (toWord (highBase 2+i))]

def copyOne (i : Nat) : XIR :=
  .seq (.blk (addr i)) (.seq (.input 222 222) (.store 223 222))

def copy : Nat → XIR
  | 0 => .blk []
  | n+1 => .seq (copy n) (copyOne n)

theorem copy_static (n : Nat) : WF (copy n) ∧ NoLoopT (copy n) ∧ ¬ Writes (copy n) 221 ∧
    hasOut (copy n) = false ∧ sizeIR (copy n) = 1+14*n ∧ ∀ t, cost (copy n) t = 1+13*n := by
  induction n with
  | zero => simp [copy,WF,NoLoopT,Writes,hasOut,sizeIR,cost,blkSteps]
  | succ n ih =>
    obtain ⟨w,nl,nw,o,z,c⟩ := ih
    simp [copy,copyOne,addr,WF,NoLoopT,Writes,hasOut,sizeIR,cost,blkSteps,cTmp,Prim.dst,w,nl,nw,o,z,c]
    omega

theorem copyOne_sem (I : Array Word) (s : St) (hs : Inv s.M) (i src : Nat)
    (hp : rd s.M 221 = toWord src)
    (top : highBase 2+i < s.M.size) (big : highBase 2+i < 2^64) (small : src+i < 2^64) :
    let t := semXIR I (copyOne i) s
    rd t.M (highBase 2+i) = I.getD (src+i) 0 ∧
    ∀ z, regs ≤ z → z ≠ highBase 2+i → rd t.M z = rd s.M z := by
  let u := semXIR I (.blk (addr i)) s
  let v := semXIR I (.input 222 222) u
  have hu : Inv u.M := inv_sem I (by simp [WF,addr,Prim.dst]) hs
  have hv : Inv v.M := inv_sem I (by simp [WF]) hu
  have e : rd u.M 222 = toWord (src+i) ∧ rd u.M 223 = toWord (highBase 2+i) := by
    unfold u
    rw [kc_blk_rd (by simp [addr,Prim.dst]) I s hs.1]
    simp [addr,kcEval,kcStep,upd,XOp.eval,hp,toWord_add]
  have he : rd v.M = upd (rd u.M) 222 (I.getD (src+i) 0) := by
    change rd (Prim.run u.M (.const 222 (I.getD (rd u.M 222).toNat 0))) = _
    rw [e.1,toNat_toWord small]
    exact rd_run_kcStep u.M (.const 222 _) (lt_of_lt_of_le (by decide : 222 < regs) hu.1)
  have haddr : rd v.M 223 = toWord (highBase 2+i) := by rw [he]; simp [upd,e.2]
  have low : regs ≤ highBase 2+i := (by decide : regs ≤ highBase 2).trans (Nat.le_add_right ..)
  obtain ⟨write,keep,_⟩ := store_sem I v hv (by decide : 223 ≠ cTmp)
    (by decide : 222 ≠ cTmp) haddr low big (by simpa only [v,u,size_sem] using top)
  dsimp only [copyOne,semXIR_seq]
  refine ⟨write.trans (by rw [he]; simp [upd]),?_⟩
  intro z hz ne
  rw [keep _ ne (by unfold regs at hz; unfold cTmp;omega)]
  exact hframe I (.seq (.blk (addr i)) (.input 222 222)) s
    (by simp [Lo,addr,Prim.dst,regs]) z hz

theorem copy_sem (I : Array Word) (s : St) (hs : Inv s.M) (src : Nat)
    (hp : rd s.M 221 = toWord src) (n : Nat)
    (top : highBase 2+n ≤ s.M.size) (big : highBase 2+n ≤ 2^64) (small : src+n ≤ 2^64) :
    let t := semXIR I (copy n) s
    Inv t.M ∧ (∀ i < n, rd t.M (highBase 2+i) = I.getD (src+i) 0) ∧
    ∀ z, regs ≤ z → (z < highBase 2 ∨ highBase 2+n ≤ z) → rd t.M z = rd s.M z := by
  have low : regs ≤ highBase 2 := by decide
  induction n with
  | zero => exact ⟨hs,by simp,fun _ _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨hu,old,rest⟩ := ih (by omega) (by omega) (by omega)
    let u := semXIR I (copy n) s
    have ptr := (frame I _ s (copy_static n).1 hs 221 (by decide) (copy_static n).2.2.1).trans hp
    obtain ⟨write,keep⟩ := copyOne_sem I u hu n src ptr (by unfold u;rw [size_sem];omega)
      (by omega) (by omega)
    refine ⟨inv_sem I (copy_static (n+1)).1 hs,?_,?_⟩
    · intro i hi
      rw [copy,semXIR_seq]
      by_cases h : i = n
      · subst i;exact write
      · exact (keep _ (by omega) (by omega)).trans (old i (by omega))
    · intro z hz range
      rw [copy,semXIR_seq]
      exact (keep z hz (by omega)).trans (rest z hz (by omega))

end Packed674.Machine.PolyLog
