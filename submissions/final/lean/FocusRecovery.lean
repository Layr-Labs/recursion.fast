import FocusSample
namespace Lvm6.FocusWire.Frozen
open RecursionFast Weighted.Tree HashBits Lvm Lvm.FS Lvm6.CompactB Lvm.Bip.FocusTail
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

lemma find_old {P D : Log} {q : ByteArray} {e : ByteArray × Digest}
    (fb : ¬FullBad (P ++ D)) (he : ((P ++ D).find? fun z => z.1 = q) = some e)
    (mem : project (q,e.2) ∈ history P) :
    (P.find? fun z => z.1 = q) = some e := by
  obtain ⟨z,hz,eq⟩ := List.mem_map.mp (List.mem_reverse.mp mem)
  have old : e.2 ∈ P.map Prod.snd :=
    List.mem_map.mpr ⟨z,(List.mem_filter.mp hz).1,asWord_inj (congrArg Entry.answer eq)⟩
  have nd := nodup_snd_of_not_fullBad fb
  rw [List.map_append,List.nodup_append] at nd
  rw [List.find?_append] at he
  cases h : P.find? _ with
  | some x => rw [h] at he; exact he
  | none =>
    rw [h] at he
    have lateE : e ∈ D := List.mem_of_find?_eq_some (show (D.find? fun z => z.1 = q) = some e from he)
    exact (nd.2.2 e.2 old e.2 (List.mem_map.mpr ⟨e,lateE,rfl⟩) rfl).elim

/-- Read the path from the root down. Once the parent was present at draw time,
the expected child key is fixed. A later matching answer is then excluded. -/
theorem climb_at_draw {P D : Log} {t pos : ℕ} (ht : t < 3) (hp : pos < 2^(26-t))
    {roots pin : Pins} (hl : (P ++ D).length ≤ logCap)
    (safe : ¬failed (pathLabel roots) pin (P ++ D))
    (s : Sample P D t pos)
    (ok : strong widths (history (P ++ D)))
    (clean : pos ∉ affected widths t (history P))
    {n k : ℕ} (len : n+k = 26-t) {a root : Digest} {xs : List Digest}
    (ann : root = roots (P ++ D.take 1) t)
    (known : ∃ f ∈ history P, f.address = ⟨t,0,0⟩ ∧ f.answer = asWord root)
    (ha : ClimbLog (P ++ D) t (26-t) n k pos a xs root) :
    ClimbLog P t (26-t) n k pos a xs root := by
  induction n generalizing k a xs with
  | zero => cases xs <;> simp [ClimbLog] at ha ⊢; assumption
  | succ n ih =>
    cases xs with
    | nil => exact False.elim ha
    | cons x xs =>
      obtain ⟨e,he,ea⟩ := ha
      have len' : n+(k+1)=26-t := by omega
      have prev := ih len' ea
      have cp : ClimbLog (P ++ []) t (26-t) n (k+1) pos e.2 xs root := by simpa using prev
      obtain ⟨eq,vis⟩ := frozen_key ht hp (by simpa using prefix_strong ok : strong widths (history (P ++ [])))
        (by simpa using clean) len' known cp
      rw [ann] at eq
      refine ⟨e,?_,prev⟩
      rw [show 26-t-1-k=n by omega] at he ⊢
      have hj : pos >>> (k+1) < 2^n := by
        rw [Nat.shiftRight_eq_div_pow,Nat.div_lt_iff_lt_mul (by positivity),← pow_add,len']
        exact hp
      have px := project_branch ht (by omega : n ≤ 26) hj a x e.2 (pos.testBit k)
      have re : relevant (branchInputMchg t n (pos >>> (k+1)) (pos.testBit k) a x) := by
        cases pos.testBit k <;> simp [relevant,branchInputMchg,
          show ∀ x : Digest, (Lvm.digestBytes x).size = 32 from fun x => x.size_toArray,
          show ∀ i j k, (header i j k false).size = 5 from fun _ _ _ => rfl]
      exact find_old (fun h => safe (.inr (.inl h))) he
        (sampled_entry ht s hl safe ok len' hp (found_mem he) re px.1 eq vis)
#print axioms climb_at_draw

theorem sampled_row {C B D : Log} {t : ℕ} (ht : t < 3)
    {roots pin : Pins} (hl : (C ++ B ++ D).length ≤ logCap)
    (safe : ¬failed (pathLabel roots) pin (C ++ B ++ D))
    {a : Prefix} (hp : a.position < 2^(26-t))
    (s : Sample (C ++ B) D t a.position)
    (clean : a.position ∉ snapshot (C ++ B) t)
    (commit : a.current = pin C t) (ann : a.current = roots (C ++ B ++ D.take 1) t)
    (ha : PrefixOk (C ++ B ++ D) t (26-t) 256 (26-t) a) :
    readRow C t a.position a.current = some a.row.data.toList := by
  have lt : charge (C ++ B ++ D) < 1 :=
    lt_of_not_ge (fun h => safe (.inr (.inr (.inr (.inr h)))))
  have ok := (sound_parts (ws:=widths) ((history_len _).trans hl) lt).2
  simp only [snapshot,ite_eq_left ht] at clean
  obtain ⟨la,ls,e,he,ea⟩ := ha
  obtain ⟨f,hf,addr,ans⟩ := root_seen ht hp (Nat.add_zero _) (by omega) ea
  have old : f ∈ history C := by
    rw [List.append_assoc,history_append] at hf
    rcases List.mem_append.mp hf with later|h
    · have no : ¬late pin (C ++ B ++ D) := fun h => safe (.inr (.inr (.inl h)))
      rw [List.append_assoc] at no
      exfalso
      apply no
      refine ⟨C.length,by simp,f,by simpa using later,?_⟩
      rw [List.take_left,addr,ans,commit]
    · exact h
  have known : ∃ g ∈ history (C ++ B), g.address = ⟨t,0,0⟩ ∧ g.answer = asWord a.current :=
    ⟨f,by rw [history_append];exact List.mem_append_right _ old,addr,ans⟩
  have chain := climb_at_draw ht hp hl safe s ok clean (Nat.add_zero _) ann known ea
  have cp : ClimbLog ((C ++ B) ++ []) t (26-t) (26-t) 0 a.position e.2
      a.siblingsRev.reverse a.current := by simpa using chain
  obtain ⟨key,vis⟩ := frozen_key ht hp
    (by simpa using prefix_strong ok : strong widths (history ((C ++ B) ++ [])))
    (by simpa using clean) (Nat.add_zero _) known cp
  rw [ann] at key
  have leaf : (project (leafInputMchg t a.position a.row,e.2)).address = ⟨t,26-t,a.position⟩ := by
    simp only [project,leafInputMchg,ByteArray.data_append,Array.toList_append]
    exact parse_header a.row.data.toList ht (by omega) hp true
  have re : relevant (leafInputMchg t a.position a.row) := by
    simp [relevant,leafInputMchg,la,show ∀ i j, (header i (26-i) j true).size = 5 from fun _ _ => rfl]
  have mem := sampled_entry ht s hl safe ok (Nat.add_zero _) hp (found_mem he) re
    (by simpa using leaf) key vis
  have found := find_old (fun h => safe (.inr (.inl h))) he mem
  exact frozen_row ht (prefix_strong ok) hp clean ⟨f,old,addr,ans⟩ ⟨la,ls,e,found,chain⟩
#print axioms sampled_row
end Lvm6.FocusWire.Frozen
