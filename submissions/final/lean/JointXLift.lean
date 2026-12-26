import Lvm6Inner4XDesc
import SparsePack004

namespace Packed674.JointInner.View
open RecursionFast Lvm Lvm.X Lvm.T Lvm6 Lvm6.X Lvm6.Inner4Ary Lvm6.Inner4Ary.XDesc
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

def lift (r : Bool) : XIR → XIR
  | .input d a => read r d a
  | .seq p q => .seq (lift r p) (lift r q)
  | .ite c p q => .ite c (lift r p) (lift r q)
  | .loopK c n k p => .loopK c n k (lift r p)
  | .loopT c n k p => .loopT c n k (lift r p)
  | x => x

def ready : XIR → Bool
  | .input d a => decide (d < regs ∧ d ≠ a)
  | .seq p q | .ite _ p q => ready p && ready q
  | .loopK _ _ _ p | .loopT _ _ _ p => ready p
  | _ => true

theorem writes (r : Bool) (p : XIR) (i : Nat) :
    Writes (lift r p) i → Writes p i := by
  induction p with
  | input d a =>
    simp [lift, read, test, offset, Writes, Prim.dst,eq_comm (a := d)]
  | seq p q hp hq | ite _ p q hp hq => exact Or.imp hp hq
  | loopK _ _ _ _ h => exact Or.imp_right (Or.imp_right h)
  | loopT _ _ _ _ h => exact Or.imp_right h
  | _ => exact id

theorem wf (r : Bool) (p : XIR) : WF p → WF (lift r p) := by
  intro h
  induction p with
  | input d a =>
    change 4 ≤ d at h
    simp [lift, read, test, offset, WF, Prim.dst,h]
  | seq p q hp hq | ite _ p q hp hq => exact ⟨hp h.1,hq h.2⟩
  | loopK c _ _ p hp | loopT c _ _ p hp =>
    exact ⟨h.1,h.2.1,fun e => h.2.2.1 (writes r p c e),hp h.2.2.2⟩
  | _ => exact h

theorem output (r : Bool) (p : XIR) (t : Nat) : outs (lift r p) t = outs p t := by
  induction p <;> simp [lift,read,test,offset,outs, *]

variable {r : Bool} {I J : Array Word}

def Matches (I J : Array Word) (r : Bool) : Prop :=
  ∀ i, J.getD i 0 = atWord I r i

private theorem iter_eq {p : XIR}
    (h : ∀ s : St, regs ≤ s.M.size → semXIR I (lift r p) s = semXIR J p s)
    (c : Nat) (k : Nat) (s : St) (hs : regs ≤ s.M.size) :
    iterL (semXIR I (lift r p)) c k s = iterL (semXIR J p) c k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [iterL,iterL,h _ hs,ih _ (by simpa using hs)]

theorem sem (matchIJ : Matches I J r) (p : XIR) (hp : ready p = true)
    (s : St) (hs : regs ≤ s.M.size) :
    semXIR I (lift r p) s = semXIR J p s := by
  induction p generalizing s with
  | input d a =>
    simp only [ready,decide_eq_true_eq] at hp
    rw [lift,read_sem _ _ _ _ _ (by omega) hp.2,semXIR,matchIJ]
    rfl
  | seq p q ih jh =>
    simp only [ready,Bool.and_eq_true] at hp
    rw [lift,semXIR_seq,semXIR_seq,ih hp.1 _ hs,jh hp.2 _ (by simpa using hs)]
  | ite c p q ih jh =>
    simp only [ready,Bool.and_eq_true] at hp
    rw [lift,semXIR_ite,semXIR_ite,ih hp.1 _ hs,jh hp.2 _ hs]
  | loopK c n k p ih | loopT c n k p ih =>
    rw [lift,semXIR,semXIR]
    exact iter_eq (ih hp) _ _ _ (by simpa using hs)
  | _ => rfl

theorem bounds (matchIJ : Matches I J r) (p : XIR) (hp : ready p = true)
    (s : St) (hs : regs ≤ s.M.size) (m n : Nat) (hm : m ≤ n)
    (h : BoundsOk J m p s) : BoundsOk I n (lift r p) s := by
  induction p generalizing s with
  | input d a =>
    simp [lift,read,test,offset,BoundsOk]
  | seq p q ih jh =>
    simp only [ready,Bool.and_eq_true] at hp
    rw [lift,boundsOk_seq,sem matchIJ _ hp.1 s hs]
    exact ⟨ih hp.1 _ hs h.1,jh hp.2 _ (by simpa using hs) h.2⟩
  | ite c p q ih jh =>
    simp only [ready,Bool.and_eq_true] at hp
    simp only [lift,BoundsOk] at h ⊢
    split at h
    · next eq => rw [ite_eq_left eq]; exact jh hp.2 _ hs h
    · next eq => rw [ite_eq_right eq]; exact ih hp.1 _ hs h
  | loopK c a k p ih =>
    rw [lift,BoundsOk]
    intro j hj
    rw [iter_eq (sem matchIJ p hp) _ _ _ (by simpa using hs)]
    exact ih hp _ (by rw [size_iterL (size_sem J p)]; simpa using hs) (h j hj)
  | loopT c a k p ih =>
    rw [lift,BoundsOk]
    refine ⟨h.1.trans (Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_left _ hm)) _),?_⟩
    intro j hj
    rw [iter_eq (sem matchIJ p hp) _ _ _ (by simpa using hs)]
    exact ih hp _ (by rw [size_iterL (size_sem J p)]; simpa using hs) (h.2 j hj)
  | _ => exact True.intro

theorem ready_inner : ready decInner4 = true := by decide +kernel

end Packed674.JointInner.View
