import Lvm6Inner4XFront
section
namespace Packed674.JointInner.Front
open RecursionFast Lvm Lvm.X Lvm.FS Lvm.T Lvm6 Lvm6.X Lvm6.Whir Lvm6.Inner4Ary
open Lvm6.Inner4Ary.XSpec Lvm6.Inner4Ary.XFront
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 100000
def logWord : Nat := 5 + 225256 / 8
def shift (right : Bool) : Nat := if right then 95808 / 8 else 1
end Packed674.JointInner.Front
end
section
section ScopeJointChain
namespace Packed674.JointInner.Front
open RecursionFast Lvm Lvm.X Lvm.FS Lvm.T Lvm6 Lvm6.X Lvm6.Whir Lvm6.Inner4Ary
open Lvm6.Inner4Ary.XSpec Lvm6.Inner4Ary.XFront
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 100000
def length (right : Bool) : Nat := if right then pzLeaf4 else pzPure4
def component (right : Bool) (π : Proof) :=
  π.extract (8 * shift right) (8 * shift right + length right)
theorem fits (right : Bool) : 8 * shift right + length right ≤ 225256 := by
  cases right <;> decide
end Packed674.JointInner.Front
end ScopeJointChain
section ScopeJointXRead
namespace Packed674.JointInner.View
open RecursionFast Lvm Lvm.X Lvm.T Lvm6 Lvm6.X Lvm6.Inner4Ary
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8000
def start (r : Bool) := 5 + Front.length r / 8
def delta (r : Bool) := Front.logWord - start r
def atWord (I : Array Word) (r : Bool) (i : Nat) : Word :=
  if i < 4 then I.getD i 0
  else if i < 5 then toWord (Front.length r)
  else if i < start r then I.getD (i + Front.shift r) 0
  else if i < 2^64 - delta r then I.getD (i + delta r) 0
  else 0
def test (d a k : Nat) (yes no : XIR) : XIR :=
  .seq (.blk [.const d (toWord k), .op .ltu d a d]) (.ite d yes no)
def offset (d a k : Nat) : XIR :=
  .seq (.blk [.const d (toWord k), .op .add d a d]) (.input d d)
def read (r : Bool) (d a : Nat) : XIR :=
  test d a 4 (.input d a)
    (test d a 5 (.blk [.const d (toWord (Front.length r))])
      (test d a (start r) (offset d a (Front.shift r))
        (test d a (2^64 - delta r) (offset d a (delta r)) (.blk [.const d 0]))))
def put (s : St) (d : Nat) (v : Word) : St := ⟨s.M.setIfInBounds d v,s.o⟩
@[simp] theorem put_size (s : St) (d : Nat) (v : Word) : (put s d v).M.size = s.M.size :=
  Array.size_setIfInBounds ..
@[simp] theorem put_twice (s : St) (d : Nat) (u v : Word) :
    put (put s d u) d v = put s d v := by
  unfold put
  dsimp only
  congr 1
  apply Array.ext
  · simp
  intro i h h'
  by_cases e : d = i <;> simp [e]
theorem test_sem (I : Array Word) (s : St) (d a k : Nat) (yes no : XIR)
    (hd : d < s.M.size) (ha : d ≠ a) (hk : k < 2^64) :
    semXIR I (test d a k yes no) s =
      if (rd s.M a).toNat < k then semXIR I yes (put s d 1)
      else semXIR I no (put s d 0) := by
  have cmp : (rd s.M a < toWord k) ↔ (rd s.M a).toNat < k := by
    rw [BitVec.lt_def,toNat_toWord hk]
  have h : semXIR I (.blk [.const d (toWord k), .op .ltu d a d]) s =
      put s d (if (rd s.M a).toNat < k then 1 else 0) := by
    simp only [semXIR,runPrims,List.foldl_cons,List.foldl_nil,Prim.run,rd_set_ne ha,
      rd_set_self hd,XOp.eval,cmp]
    exact put_twice s d _ _
  rw [test,semXIR_seq,h,semXIR_ite]
  split <;> simp [put,rd_set_self hd]
theorem offset_sem (I : Array Word) (s : St) (d a k : Nat)
    (hd : d < s.M.size) (ha : d ≠ a) (hk : (rd s.M a).toNat + k < 2^64) :
    semXIR I (offset d a k) s = put s d (I.getD ((rd s.M a).toNat + k) 0) := by
  have h : semXIR I (.blk [.const d (toWord k), .op .add d a d]) s =
      put s d (rd s.M a + toWord k) := by
    simp only [semXIR,runPrims,List.foldl_cons,List.foldl_nil,Prim.run,rd_set_ne ha,
      rd_set_self hd,XOp.eval]
    exact put_twice s d _ _
  have addr : (rd s.M a + toWord k).toNat = (rd s.M a).toNat + k := by
    rw [BitVec.toNat_add,toNat_toWord (by omega),Nat.mod_eq_of_lt hk]
  rw [offset,semXIR_seq,h,semXIR]
  simp only [put,rd_set_self hd,addr]
  exact put_twice s d _ _
theorem read_sem (I : Array Word) (s : St) (r : Bool) (d a : Nat)
    (hd : d < s.M.size) (ha : d ≠ a) :
    semXIR I (read r d a) s = put s d (atWord I r (rd s.M a).toNat) := by
  have h1 : start r + Front.shift r < 2^64 := by cases r <;> decide
  have h2 : 2^64 - delta r < 2^64 := by cases r <;> decide
  have h3 : ∀ v, rd (put s d v).M a = rd s.M a := fun _ => rd_set_ne ha
  rw [read,atWord,test_sem _ _ _ _ _ _ _ hd ha (by decide)]
  split
  · rw [semXIR,h3]
    exact put_twice s d _ _
  rw [test_sem _ _ _ _ _ _ _ (by simpa using hd) ha (by decide),h3]
  split
  · rw [put_twice]; exact put_twice s d _ _
  rw [put_twice,test_sem _ _ _ _ _ _ _ (by simpa using hd) ha (by omega),h3]
  split
  · rw [put_twice,offset_sem _ _ _ _ _ (by simpa using hd) ha (by rw [h3]; omega),h3,put_twice]
  rw [put_twice,test_sem _ _ _ _ _ _ _ (by simpa using hd) ha h2,h3]
  split
  · rw [put_twice,offset_sem _ _ _ _ _ (by simpa using hd) ha (by rw [h3]; omega),h3,put_twice]
  · rw [put_twice]; exact put_twice s d _ _
end Packed674.JointInner.View
end ScopeJointXRead
end
