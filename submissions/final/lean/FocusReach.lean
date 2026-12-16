import FocusTape
namespace Lvm6.FocusWire.Frozen
open RecursionFast Weighted.Tree HashBits Lvm Lvm.FS Lvm6.CompactB Lvm.Bip Lvm.X
set_option maxHeartbeats 3000000
set_option maxRecDepth 15000

lemma suffix_append (p : ByteArray) (t d j : ℕ) (b : Bool) :
    suffix5 (p ++ header t d j b) = (header t d j b).data.toList := by
  rw [suffix5,ByteArray.size_append,show (header t d j b).size = 5 from rfl,Nat.add_sub_cancel,
    ByteArray.data_append,Array.toList_append,List.drop_left' (by simp)]

lemma same_project {x y : ByteArray × Digest} (h : project x = project y) : x = y := by
  apply Prod.ext
  · have eq : x.1.data.toList = y.1.data.toList := congrArg Entry.body h
    exact ByteArray.ext (Array.toList_inj.mp eq)
  · exact asWord_inj (congrArg Entry.answer h)

lemma tape_hit {C D : Log} {t d j pos : ℕ} (ht : t < 3) (hd : d ≤ 26-t) (hj : j < 2^d)
    (hp : j = pos / 2^(26-t-d))
    (ok : strong widths (history (C ++ D))) (clean : pos ∉ affected widths t (history (C ++ D)))
    {e : ByteArray × Digest} (mem : project e ∈ history C) (i : Bool)
    (sz : e.1.size = if i then 69 else 261)
    (suf : suffix5 e.1 = (header t d j (!i)).data.toList) :
    mchgFindEntry C i t d j (masked (bits t d) e.2) = some e := by
  have shape (q : ByteArray) (len : q.size = if i then 69 else 261)
      (tail : suffix5 q = (header t d j (!i)).data.toList) :
      relevant q ∧ parseAddress q.data.toList = ⟨t,d,j⟩ := by
    have eq := parse_header (q.data.toList.take (q.size-5)) ht (by omega : d ≤ 26) hj (!i)
    rw [← tail,suffix5,List.take_append_drop] at eq
    exact ⟨by cases i <;> simp [relevant,len],eq⟩
  obtain ⟨x,hx,eq⟩ := List.mem_map.mp (List.mem_reverse.mp mem)
  obtain rfl := same_project eq
  have em := (List.mem_filter.mp hx).1
  unfold mchgFindEntry
  cases h : C.find? _ with
  | none =>
    exact False.elim (List.find?_eq_none.mp h x em ((exact_entry ht hd hj i _ x).mpr ⟨sz,suf,rfl⟩))
  | some y =>
    obtain ⟨len,tail,m⟩ := (exact_entry ht hd hj i _ y).mp (List.find?_some h)
    have sx := shape x.1 sz suf
    have sy := shape y.1 len tail
    exact congrArg some (same_project (clean_node ht hd hj hp (strong_top ok) clean
      (List.mem_append_left _ (List.mem_of_find?_eq_some h)) (List.mem_append_left _ em)
      sy.1 sx.1 sy.2 sx.2 m))

lemma mask_twice (b : ℕ) (x : Digest) : masked b (masked b x) = masked b x := by
  apply asWord_inj
  apply Fin.ext
  simp only [mask_keep,keep,Nat.mod_mod]

theorem tape_walk {C D : Log} {t pos : ℕ} (ht : t < 3) (hp : pos < 2^(26-t))
    (ok : strong widths (history (C ++ D)))
    (clean : pos ∉ affected widths t (history (C ++ D)))
    {n k : ℕ} (len : n+k = 26-t) {a root : Digest} {xs : List Digest}
    (known : ∃ f ∈ history C, f.address = ⟨t,0,0⟩ ∧ f.answer = asWord root)
    (ha : ClimbLog (C ++ D) t (26-t) n k pos a xs root) :
    followPathMchg t (26-t) C (26-t) pos root =
    followPathMchg t (26-t) C k pos (masked (bits t n) a) := by
  induction n generalizing k a xs with
  | zero =>
    cases xs <;> simp [ClimbLog] at ha
    have eq : masked (bits t 0) a = a := by
      apply asWord_inj
      apply Fin.ext
      rw [mask_keep]
      exact Nat.mod_eq_of_lt (asWord a).isLt
    rw [eq,ha,show k=26-t by omega]
  | succ n ih =>
    cases xs with
    | nil => exact False.elim ha
    | cons x xs =>
      obtain ⟨e,he,ea⟩ := ha
      have len' : n+(k+1)=26-t := by omega
      rw [ih len' ea,followPathMchg]
      have vis := (frozen_key ht hp ok clean len' known ea).2
      have hj : pos >>> (k+1) < 2^n := by
        rw [Nat.shiftRight_eq_div_pow,Nat.div_lt_iff_lt_mul (by positivity),← pow_add,
          show n+(k+1)=26-t by omega]
        exact hp
      rw [show 26-t-1-k=n by omega] at he
      have px := project_branch ht (by omega : n ≤ 26) hj a x e.2 (pos.testBit k)
      have re : relevant (branchInputMchg t n (pos >>> (k+1)) (pos.testBit k) a x) := by
        cases pos.testBit k <;> simp [relevant,branchInputMchg,
          show ∀ x : Digest, (Lvm.digestBytes x).size = 32 from fun x => x.size_toArray,
          show ∀ i j k, (header i j k false).size = 5 from fun _ _ _ => rfl]
      have mem := visible_mem ht hp ok clean (by omega : n+(k+1)=26-t) vis
        (in_history (found_mem he) re) px.1 rfl
      have hit := tape_hit ht (by omega : n ≤ 26-t) hj
        (by rw [Nat.shiftRight_eq_div_pow,show 26-t-n=k+1 by omega]) ok clean mem true
        (by cases pos.testBit k <;> simp [branchInputMchg,show ∀ z : Digest, (Lvm.digestBytes z).size = 32 from fun z => z.size_toArray,
          show ∀ i j k, (header i j k false).size = 5 from fun _ _ _ => rfl])
        (suffix_append _ _ _ _ false)
      simp only [readStepMchg,show 26-t-(k+1)=n by omega,show 26-t-n=k+1 by omega,
        show 26-t-1-n=k by omega,← Nat.shiftRight_eq_div_pow]
      dsimp only at hit
      rw [hit,Option.map_some,Option.bind_some]
      apply congrArg (followPathMchg t (26-t) C k pos)
      unfold focusChild
      rw [Nat.shiftRight_eq_div_pow]
      have sel := px.2
      cases b : pos.testBit k
      · rw [ite_eq_left ((testBit_eq_div_mod pos k).mp b)]
        rw [b] at sel
        exact (congrArg (masked _) (asWord_inj sel)).trans (mask_twice _ _)
      · rw [ite_eq_right (fun h => Bool.noConfusion (b.symm.trans ((testBit_eq_div_mod pos k).mpr h)))]
        rw [b] at sel
        exact (congrArg (masked _) (asWord_inj sel)).trans (mask_twice _ _)
#print axioms tape_walk

def tapeRow (L : Log) (t h p : ℕ) (root : Digest) :=
  ((followPathMchg t h L h p root).bind (mchgFindEntry L false t h p)).map fun e => xQb e.1
theorem frozen_tape {C D : Log} {t : ℕ} (ht : t < 3)
    (ok : strong widths (history (C ++ D)))
    {a : Prefix} (hp : a.position < 2^(26-t))
    (clean : a.position ∉ affected widths t (history (C ++ D)))
    (known : ∃ f ∈ history C, f.address = ⟨t,0,0⟩ ∧ f.answer = asWord a.current)
    (ha : PrefixOk (C ++ D) t (26-t) 256 (26-t) a) :
    tapeRow C t (26-t) a.position a.current = some (leafInputMchg t a.position a.row).data.toList := by
  obtain ⟨la,_,e,he,ea⟩ := ha
  obtain ⟨key,vis⟩ := frozen_key ht hp ok clean (Nat.add_zero _) known ea
  have leaf : (project (leafInputMchg t a.position a.row,e.2)).address = ⟨t,26-t,a.position⟩ := by
    simp only [project,leafInputMchg,ByteArray.data_append,Array.toList_append]
    exact parse_header a.row.data.toList ht (by omega) hp true
  have re : relevant (leafInputMchg t a.position a.row) := by
    simp [relevant,leafInputMchg,la,show ∀ i j, (header i (26-i) j true).size = 5 from fun _ _ => rfl]
  have mem := visible_mem ht hp ok clean (Nat.add_zero _) vis
    (in_history (found_mem he) re) (by simpa using leaf) rfl
  have hit := tape_hit ht (le_refl _) hp (by simp) ok clean mem false
    (by simp [leafInputMchg,la,show ∀ i j, (header i (26-i) j true).size = 5 from fun _ _ => rfl])
    (suffix_append _ _ _ _ true)
  dsimp only at hit
  rw [tapeRow,tape_walk ht hp ok clean (Nat.add_zero _) known ea,followPathMchg,Option.bind_some,hit]
  rfl
#print axioms frozen_tape
end Lvm6.FocusWire.Frozen
