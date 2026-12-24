import JointFront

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

def fs (right : Bool) (π : Proof) (p : Nat) (a : Digest) :=
  if p = 0 then Lvm.FS.toQ V.q06
  else Lvm.digestBytes a ++ π.extract (message right p).1 ((message right p).1 + (message right p).2)

theorem fits (right : Bool) : 8 * shift right + length right ≤ 225256 := by
  cases right <;> decide

theorem ok (right : Bool) : (original right).all (msgOk4 (length right)) = true := by
  cases right
  · exact chainOKPure4.1
  · exact chainOKLeaf4.1

theorem messages_ok (right : Bool) : (messages right).all (msgOk4 225256) = true := by
  apply List.all_eq_true.mpr
  intro m hm
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hm
  have good := List.all_eq_true.mp (ok right) e he
  have bound := fits right
  simp only [relocate, msgOk4, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at good ⊢
  exact ⟨⟨⟨by rw [Nat.add_mod, Nat.mul_mod_right]; simp [good.1.1.1], good.1.1.2⟩, by exact decide_eq_true (by omega)⟩, decide_eq_true good.2⟩

private theorem subpacket (b : ByteArray) (a c d e : Nat) (h : c + e ≤ d - a) (_h2 : d ≤ b.size) :
    (b.extract a d).extract c (c + e) = b.extract (a + c) (a + c + e) := by
  apply ByteArray.ext
  apply Array.ext'
  simp only [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]
  rw [List.drop_take, List.take_take]
  have hm : min (c + e - c) (d - a - c) = e := by omega
  rw [hm, List.drop_drop]
  have ha : a + c + e - (a + c) = e := by omega
  rw [ha]

theorem fs_eq (right : Bool) (π : Proof) (hs : π.size = 225256) :
    fs right π = (if right then fsQLeaf4 else fsQPure4) (component right π) := by
  funext p a
  let m := (original right).getD (p - 1) (0, 0)
  have reduced : (if right then fsQLeaf4 else fsQPure4) (component right π) p a =
      if p = 0 then Lvm.FS.toQ V.q06 else
        Lvm.digestBytes a ++ (component right π).extract m.1 (m.1 + m.2) := by
    cases right <;> rfl
  rw [reduced, fs]
  split
  · rfl
  by_cases h : p - 1 < (original right).length
  · have eq : message right p = relocate right m := by
      simp only [message, messages, m, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem h, Option.map_some, Option.getD_some]
    have good : msgOk4 (length right) m = true := by
      unfold m
      rw [List.getD_eq_getElem _ _ h]
      exact List.all_eq_true.mp (ok right) _ (List.getElem_mem h)
    simp only [msgOk4, Bool.and_eq_true, decide_eq_true_eq] at good
    have bound := fits right
    rw [eq, component, subpacket _ _ _ _ _ (by omega) (by omega)]
    rfl
  · have hm : m = (0,0) := by simp [m, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : (original right).length ≤ p-1)]
    have he : message right p = (0,0) := by
      have n : (messages right).length ≤ p - 1 := by simp [messages]; omega
      simp [message, List.getD_eq_getElem?_getD, List.getElem?_eq_none n]
    simp [he, hm]

theorem scan (right : Bool) (c : Digest) (π : Proof) (L : Log) (hs : π.size = 225256)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64) (nh : ¬ StateHit L)
    (s : St) (hM : Inv s.M) (hsz : chEnd ≤ s.M.size) :
    let s' := semXIR (extractorInput c π L).toArray (chainIR logWord (count right) (table right) sd6) s
    ∀ p < count right, ∀ d,
      fmAns ((if right then fsQLeaf4 else fsQPure4) (component right π)) zeroDL L p = some d →
      ∀ m < 4, rd s'.M (ansB + 4 * p + m) = (packBytes d.toList).getD m 0 := by
  have n : count right = (messages right).length + 1 := by
    simp only [messages, List.length_map]; cases right <;> rfl
  have lim : count right ≤ 1024 := by
    unfold count; rw [chainOKLeaf4.2.1, chainOKPure4.2.1]; split <;> decide
  rw [← fs_eq right π hs]
  exact (chain4_sem_gen (msg := message right) (fsQ := fs right) (pL := logWord)
    (by rfl) n lim (by decide) (fun _ => rfl) (fun _ _ _ => rfl) (messages_ok right)
    c π L hs hq ht nh s hM hsz).1

end Packed674.JointInner.Front
end ScopeJointChain

section ScopeJointXRead
namespace Packed674.JointInner.View
open RecursionFast Lvm Lvm.X Lvm.T Lvm6 Lvm6.X Lvm6.Inner4Ary
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8000

/-- A component is a contiguous subproof and shares the entire oracle log. -/
def start (r : Bool) := 5 + Front.length r / 8
def delta (r : Bool) := Front.logWord - start r

def atWord (I : Array Word) (r : Bool) (i : Nat) : Word :=
  if i < 4 then I.getD i 0
  else if i < 5 then toWord (Front.length r)
  else if i < start r then I.getD (i + Front.shift r) 0
  else if i < 2^64 - delta r then I.getD (i + delta r) 0
  else 0

/-- Each address test borrows only the destination, immediately overwritten
    by the selected arm. No additional scratch cells or aliasing assumptions
    about indirect loads and stores are needed. -/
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
