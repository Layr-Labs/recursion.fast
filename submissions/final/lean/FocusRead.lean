import FocusPaths
namespace Lvm6.FocusWire
open RecursionFast Weighted.Tree HashBits Lvm Lvm.FS Lvm6.CompactB
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000

theorem bind_value {α β : Type} (a : α) (f : α → Option β) : (some a >>= f) = f a := rfl
def lookupNode (L : Log) (t d j : ℕ) (key : HashBits.Word) : Option Entry :=
  (L.find? fun e => relevant e.1 && decide ((project e).address = ⟨t,d,j⟩) &&
      decide (asWord (masked (bits t d) e.2) = key)).map project

theorem lookupNode_ok {L : Log} {t d j pos : ℕ} (ht : t < 3) (hd : d ≤ 26-t)
    (hj : j < 2^d) (hp : j = pos / 2^(26-t-d))
    (top : topBinding widths (history L))
    (clean : pos ∉ affected widths t (history L))
    {e : ByteArray × Digest} (he : e ∈ L) (re : relevant e.1)
    (ha : (project e).address = ⟨t,d,j⟩) :
    lookupNode L t d j (asWord (masked (bits t d) e.2)) = some (project e) := by
  unfold lookupNode
  cases h : L.find? _ with
  | none =>
    have bad := List.find?_eq_none.mp h e he
    simp [ha,re] at bad
  | some f =>
    have hf := List.mem_of_find?_eq_some h
    have hit := List.find?_some h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hit
    exact congrArg some (clean_node ht hd hj hp top clean hf he hit.1.1 re hit.1.2 ha
      (asWord_inj hit.2))

def keyAt (L : Log) (t pos : ℕ) (root : Digest) : ℕ → Option HashBits.Word
  | 0 => some (asWord (masked (bits t 0) root))
  | n+1 => do
    let key ← keyAt L t pos root n
    let e ← lookupNode L t n (pos >>> (26-t-n)) key
    return if pos.testBit (26-t-n-1) then e.right else e.left

def readRow (L : Log) (t pos : ℕ) (root : Digest) : Option (List UInt8) := do
  let key ← keyAt L t pos root (26-t)
  let e ← lookupNode L t (26-t) pos key
  return e.body.take 256

theorem keyAt_ok {L : Log} {t pos : ℕ} (ht : t < 3) (hp : pos < 2^(26-t))
    (top : topBinding widths (history L))
    (clean : pos ∉ affected widths t (history L))
    {n k : ℕ} (len : n+k = 26-t) {a root : Digest} {xs : List Digest}
    (ha : ClimbLog L t (26-t) n k pos a xs root) :
    keyAt L t pos root n = some (asWord (masked (bits t n) a)) := by
  induction n generalizing k a xs with
  | zero =>
    cases xs <;> simp [ClimbLog] at ha
    rw [ha,keyAt]
  | succ n ih =>
    cases xs with
    | nil => exact False.elim ha
    | cons x xs =>
      obtain ⟨e,he,ea⟩ := ha
      have eq := ih (by omega : n+(k+1)=26-t) ea
      have hj : pos >>> (k+1) < 2^n := by
        rw [Nat.shiftRight_eq_div_pow,Nat.div_lt_iff_lt_mul (by positivity),← pow_add,
          show n+(k+1)=26-t by omega]
        exact hp
      rw [show 26-t-1-k=n by omega] at he
      have px := project_branch ht (by omega : n ≤ 26) hj a x e.2 (pos.testBit k)
      have hit := lookupNode_ok ht (by omega : n ≤ 26-t) hj
        (by rw [Nat.shiftRight_eq_div_pow,show 26-t-n=k+1 by omega]) top clean (found_mem he)
        (by cases pos.testBit k <;> simp [relevant,branchInputMchg,
          show ∀ x : Digest, (Lvm.digestBytes x).size = 32 from fun x => x.size_toArray,
          show ∀ i j k, (header i j k false).size = 5 from fun _ _ _ => rfl]) px.1
      simp only [keyAt,eq,show 26-t-n=k+1 by omega,Nat.add_sub_cancel,bind_value]
      dsimp only at hit
      rw [hit]
      exact congrArg some px.2

theorem readRow_ok {L : Log} {t : ℕ} (ht : t < 3) (top : topBinding widths (history L))
    {a : Prefix} (hp : a.position < 2^(26-t)) (clean : a.position ∉ affected widths t (history L))
    (ha : PrefixOk L t (26-t) 256 (26-t) a) :
    readRow L t a.position a.current = some a.row.data.toList := by
  obtain ⟨la,_,e,he,ea⟩ := ha
  have key := keyAt_ok ht hp top clean (Nat.add_zero _) ea
  have leaf : (project (leafInputMchg t a.position a.row,e.2)).address = ⟨t,26-t,a.position⟩ := by
    simp only [project,leafInputMchg,ByteArray.data_append,Array.toList_append]
    exact parse_header a.row.data.toList ht (by omega) hp true
  have hit := lookupNode_ok ht (le_refl _) hp (by simp) top clean (found_mem he)
    (by simp [relevant,leafInputMchg,la,show ∀ i j, (header i (26-i) j true).size = 5 from fun _ _ => rfl]) leaf
  dsimp only at hit
  simp only [readRow,key,bind_value,hit]
  change some ((leafInputMchg t a.position a.row).data.toList.take 256) = _
  rw [leafInputMchg,ByteArray.data_append,Array.toList_append,List.take_left' (by simpa using la)]
#print axioms readRow_ok

def excessRead (L : Log) : Prop :=
  ∃ t < 3, ∃ xs : Finset ℕ, Focus.deltaA t < xs.card ∧ ∀ x ∈ xs,
    ∃ a : Prefix, a.position = x ∧ a.position < 2^(26-t) ∧
      PrefixOk L t (26-t) 256 (26-t) a ∧
      readRow L t x a.current ≠ some a.row.data.toList

theorem no_excessRead (L : Log) (size : L.length ≤ 2^96)
    (safe : charge L < 1) : ¬ excessRead L := by
  have len := (history_len L).trans size
  obtain ⟨risk_ok,top⟩ := sound_parts (ws:=widths) len safe
  rintro ⟨t,ht,xs,hcard,hxs⟩
  have sub : xs ⊆ affected widths t (history L) := by
    intro x hx
    obtain ⟨a,ha,hp,h1,hne⟩ := hxs x hx
    subst x
    by_contra clean
    exact hne (readRow_ok ht top hp clean h1)
  exact not_lt.mpr ((Finset.card_le_card sub).trans (focus_bound _ t ht len risk_ok)) hcard

theorem reader_security (ask : Log → Option ByteArray) (m : ℕ) (budget : m ≤ 2^96) :
    rowRisk excessRead ask m [] ≤ m*(1024/2^139) := by
  have emptyCase : charge [] = 0 := empty_total _
  simpa only [emptyCase,zero_add] using row_bound excessRead no_excessRead ask m [] (by simpa)
#print axioms reader_security
end Lvm6.FocusWire
