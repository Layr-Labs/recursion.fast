import FocusFreeze
namespace Lvm6.FocusWire.Frozen
open RecursionFast Weighted.Tree HashBits Lvm Lvm.FS Lvm6.CompactB
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000

lemma high_parent {v : Address} (ht : v.tree < 3) (hd : v.depth ≤ 26-v.tree)
    (h : 224 ≤ width widths v) : high widths (parent v) := by
  have all : ∀ t : Fin 3, ∀ d : Fin 27, 224 ≤ width widths ⟨t,d,0⟩ →
      high widths (parent ⟨t,d,0⟩) := by
    unfold high
    decide +kernel
  exact all ⟨v.tree,ht⟩ ⟨v.depth,by omega⟩ h

lemma earlier {e f : Entry} {pre later : List Entry} {pos : ℕ}
    (ht : e.address.tree < 3) (hd : 1 ≤ e.address.depth)
    (hl : e.address.depth ≤ 26-e.address.tree)
    (hj : e.address.index < 2^e.address.depth)
    (hp : pos ∈ descendants e.address (height widths e.address.tree))
    (ha : f.address = parent e.address)
    (he : keep (width widths e.address) e.answer =
      keep (width widths e.address) (childLabel e.address f))
    (hf : f ∈ pre) (mem : e ∈ later ++ pre)
    (ok : strong widths (later ++ pre))
    (clean : pos ∉ affected widths e.address.tree (later ++ pre)) : e ∈ pre := by
  classical
  induction later with
  | nil => exact mem
  | cons z zs ih =>
    rcases List.mem_cons.mp mem with hz|hz
    · subst z
      have old : f ∈ zs ++ pre := List.mem_append_right _ hf
      by_cases hi : 224 ≤ width widths e.address
      · have fh : high widths f.address := ha.symm ▸ high_parent ht hl hi
        have no := ok.2.resolve_left (by intro h; exact h (.inr hi))
        have he' := congrArg (fun n : ℕ => n % 2^224) he
        have dvd : (2:ℕ)^224 ∣ 2^(width widths e.address) := pow_dvd_pow 2 hi
        simp only [keep,Nat.mod_mod_of_dvd _ dvd] at he'
        exact False.elim (no ((membership hd _ _ _).mpr
          ⟨f,List.mem_filter.mpr ⟨old,decide_eq_true fh⟩,Or.inr ⟨ha,he'.symm⟩⟩))
      · have hv : eligible widths e.address := by
          have h := pos_focus ht hl
          simp only [bits,show e.address.depth ≠ 0 by omega,↓reduceIte] at h
          exact ⟨hd,by rwa [ht_focus ht],hj,h,by omega⟩
        exact False.elim (clean (parent_hit _ _ hv old ha he hp))
    · exact ih hz ok.1 (fun bad => clean (affected_cons z bad))

lemma history_append (C D : Log) : history (C ++ D) = history D ++ history C := by
  simp [history]

lemma early_lookup {C D : Log} {t d j : ℕ} {key : HashBits.Word} {e : Entry}
    (mem : e ∈ history C)
    (h : lookupNode (C ++ D) t d j key = some e) :
    lookupNode C t d j key = some e := by
  unfold lookupNode at *
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp mem)
  obtain ⟨f,hf,he⟩ := Option.map_eq_some_iff.mp h
  have hit := List.find?_some hf
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hit
  have eq : f.2 = q.2 := asWord_inj (congrArg Entry.answer he)
  rw [List.find?_append] at hf
  cases hc : C.find? _ with
  | none =>
    have bad := List.find?_eq_none.mp hc q (List.mem_filter.mp hq).1
    simp only [Bool.and_eq_true,decide_eq_true_eq] at bad
    exact False.elim (bad ⟨⟨(List.mem_filter.mp hq).2,he ▸ hit.1.2⟩,eq ▸ hit.2⟩)
  | some g =>
    rw [hc] at hf
    have : g = f := Option.some.inj hf
    exact congrArg some ((congrArg project this).trans he)
#print axioms earlier
def visible (C : Log) (t n k pos : ℕ) (a : Digest) : Prop :=
  ∃ f ∈ history C,
    if n = 0 then f.address = ⟨t,0,0⟩ ∧ f.answer = asWord a
    else f.address = ⟨t,n-1,pos >>> (k+1)⟩ ∧
      (if pos.testBit k then f.right else f.left) = asWord (masked (bits t n) a)

lemma visible_mem {C D : Log} {t n k pos : ℕ} (ht : t < 3) (hp : pos < 2^(26-t))
    (ok : strong widths (history (C ++ D)))
    (clean : pos ∉ affected widths t (history (C ++ D)))
    (len : n+k=26-t) {a : Digest} (vis : visible C t n k pos a)
    {e : Entry} (mem : e ∈ history (C ++ D))
    (addr : e.address = ⟨t,n,pos >>> k⟩) (ans : e.answer = asWord a) :
    e ∈ history C := by
  obtain ⟨f,hf,h⟩ := vis
  have hj : pos >>> k < 2^n := by
    rw [Nat.shiftRight_eq_div_pow,Nat.div_lt_iff_lt_mul (by positivity),← pow_add,len]
    exact hp
  split at h
  · rename_i hz
    subst n
    rw [show pos >>> k = 0 from Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)] at addr
    have sub : f ∈ history (C ++ D) := by rw [history_append]; exact List.mem_append_right _ hf
    have eq := strong_top ok _ (.inl (show (⟨t,0,0⟩ : Address).depth = 0 from rfl))
      e mem f sub addr h.1 (by simp [label,ans,h.2])
    rwa [eq]
  · rename_i hn
    rw [history_append] at mem ok clean
    refine earlier (e:=e) (f:=f) (pos:=pos) (by rw [addr];exact ht)
      (by rw [addr];change 1 ≤ n;omega) (by rw [addr];change n ≤ 26-t;omega)
      (by rw [addr];exact hj) ?_ ?_ ?_ hf mem ok (by rwa [addr])
    · rw [addr]
      simp only [descendants,ht_focus ht,Finset.mem_image,Finset.mem_range,
        show 26-t-n=k by omega,Nat.shiftRight_eq_div_pow]
      exact ⟨pos % 2^k,Nat.mod_lt _ (by positivity),by rw [mul_comm]; exact Nat.div_add_mod _ _⟩
    · rw [h.1,addr]
      simp only [parent,Nat.shiftRight_eq_div_pow,pow_succ,Nat.div_div_eq_div_mul]
    · rw [addr,ans]
      have hw : width widths ⟨t,n,pos >>> k⟩ = bits t n := by simp [width,bits,hn]
      have hh : childLabel ⟨t,n,pos >>> k⟩ f = asWord (masked (bits t n) a) := by
        rw [← h.2]
        simp only [childLabel,Nat.shiftRight_eq_div_pow,← testBit_eq_div_mod]
        cases pos.testBit k <;> simp
      rw [hh,hw]
      unfold keep
      rw [mask_keep,keep,Nat.mod_mod]
#print axioms visible_mem

theorem frozen_key {C D : Log} {t pos : ℕ} (ht : t < 3) (hp : pos < 2^(26-t))
    (ok : strong widths (history (C ++ D)))
    (clean : pos ∉ affected widths t (history (C ++ D)))
    {n k : ℕ} (len : n+k = 26-t) {a root : Digest} {xs : List Digest}
    (known : ∃ f ∈ history C, f.address = ⟨t,0,0⟩ ∧ f.answer = asWord root)
    (ha : ClimbLog (C ++ D) t (26-t) n k pos a xs root) :
    keyAt C t pos root n = some (asWord (masked (bits t n) a)) ∧ visible C t n k pos a := by
  induction n generalizing k a xs with
  | zero =>
    cases xs <;> simp [ClimbLog] at ha
    rw [ha,keyAt]
    exact ⟨rfl,known⟩
  | succ n ih =>
    cases xs with
    | nil => exact False.elim ha
    | cons x xs =>
      obtain ⟨e,he,ea⟩ := ha
      obtain ⟨eq,vis⟩ := ih (by omega : n+(k+1)=26-t) ea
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
      have hit := early_lookup mem (lookupNode_ok ht (by omega : n ≤ 26-t) hj
        (by rw [Nat.shiftRight_eq_div_pow,show 26-t-n=k+1 by omega]) (strong_top ok) clean
        (found_mem he) re px.1)
      refine ⟨?_,⟨_,mem,?_⟩⟩
      · simp only [keyAt,eq,show 26-t-n=k+1 by omega,Nat.add_sub_cancel,bind_value]
        dsimp only at hit
        rw [hit]
        exact congrArg some px.2
      · simp only [Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel]
        exact px

theorem frozen_row {C D : Log} {t : ℕ} (ht : t < 3)
    (ok : strong widths (history (C ++ D)))
    {a : Prefix} (hp : a.position < 2^(26-t))
    (clean : a.position ∉ affected widths t (history (C ++ D)))
    (known : ∃ f ∈ history C, f.address = ⟨t,0,0⟩ ∧ f.answer = asWord a.current)
    (ha : PrefixOk (C ++ D) t (26-t) 256 (26-t) a) :
    readRow C t a.position a.current = some a.row.data.toList := by
  obtain ⟨la,_,e,he,ea⟩ := ha
  obtain ⟨key,vis⟩ := frozen_key ht hp ok clean (Nat.add_zero _) known ea
  have leaf : (project (leafInputMchg t a.position a.row,e.2)).address = ⟨t,26-t,a.position⟩ := by
    simp only [project,leafInputMchg,ByteArray.data_append,Array.toList_append]
    exact parse_header a.row.data.toList ht (by omega) hp true
  have re : relevant (leafInputMchg t a.position a.row) := by
    simp [relevant,leafInputMchg,la,show ∀ i j, (header i (26-i) j true).size = 5 from fun _ _ => rfl]
  have mem := visible_mem ht hp ok clean (Nat.add_zero _) vis
    (in_history (found_mem he) re) (by simpa using leaf) rfl
  have hit := early_lookup mem (lookupNode_ok ht (le_refl _) hp (by simp) (strong_top ok)
    clean (found_mem he) re leaf)
  dsimp only at hit
  simp only [readRow,key,bind_value,hit]
  change some ((leafInputMchg t a.position a.row).data.toList.take 256) = _
  rw [leafInputMchg,ByteArray.data_append,Array.toList_append,List.take_left' (by simpa using la)]
#print axioms frozen_row

def excessFrozen (L : Log) : Prop :=
  ∃ t < 3, ∃ xs : Finset ℕ, Focus.deltaA t < xs.card ∧ ∀ x ∈ xs,
    ∃ (C D : Log) (a : Prefix), C ++ D = L ∧ a.position = x ∧ a.position < 2^(26-t) ∧
      (∃ f ∈ history C, f.address = ⟨t,0,0⟩ ∧ f.answer = asWord a.current) ∧
      PrefixOk L t (26-t) 256 (26-t) a ∧
      readRow C t x a.current ≠ some a.row.data.toList

theorem no_excessFrozen (L : Log) (size : L.length ≤ 2^96)
    (safe : charge L < 1) : ¬ excessFrozen L := by
  have len := (history_len L).trans size
  obtain ⟨risk_ok,ok⟩ := sound_parts (ws:=widths) len safe
  rintro ⟨t,ht,xs,hcard,hxs⟩
  have sub : xs ⊆ affected widths t (history L) := by
    intro x hx
    obtain ⟨C,D,a,hlog,ha,hp,known,h1,hne⟩ := hxs x hx
    subst x L
    by_contra clean
    exact hne (frozen_row ht ok hp clean known h1)
  exact not_lt.mpr ((Finset.card_le_card sub).trans (focus_bound _ t ht len risk_ok)) hcard

theorem frozen_security (ask : Log → Option ByteArray) (m : ℕ) (budget : m ≤ 2^96) :
    rowRisk excessFrozen ask m [] ≤ m*(1024/2^139) := by
  have emptyCase : charge [] = 0 := empty_total _
  simpa only [emptyCase,zero_add] using row_bound excessFrozen no_excessFrozen ask m [] (by simpa)
#print axioms frozen_security
end Lvm6.FocusWire.Frozen
