import FocusLater
namespace Lvm6.FocusWire.Frozen
open RecursionFast Weighted.Tree HashBits Lvm Lvm.FS Lvm6.CompactB Lvm.Bip.FocusTail
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

lemma prefix_strong {P D : Log} (ok : strong widths (history (P ++ D))) :
    strong widths (history P) := by
  rw [history_append] at ok
  generalize history D = xs at ok
  induction xs with
  | nil => exact ok
  | cons e xs ih => exact ih ok.1

lemma key_prefix (P : Log) (t p q : ℕ) (root : Digest) {d : ℕ} (hd : d ≤ 26-t)
    (eq : p >>> (26-t-d) = q >>> (26-t-d)) :
    keyAt P t p root d = keyAt P t q root d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have prev := congrArg (fun x : ℕ => x >>> 1) eq
    simp only [Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,← pow_add,show 26-t-(d+1)+1=26-t-d by omega] at prev
    rw [← Nat.shiftRight_eq_div_pow,← Nat.shiftRight_eq_div_pow] at prev
    have bit : p.testBit (26-t-d-1) = q.testBit (26-t-d-1) := by
      rw [Nat.sub_sub]
      simp only [Nat.shiftRight_eq_div_pow] at eq
      have f := (testBit_eq_div_mod p (26-t-(d+1))).trans (by rw [eq]; exact (testBit_eq_div_mod q _).symm : _ ↔ q.testBit (26-t-(d+1)) = false)
      cases h : p.testBit (26-t-(d+1)) <;> cases i : q.testBit (26-t-(d+1)) <;> simp_all
    rw [keyAt,keyAt,ih (by omega) prev,prev,bit]

lemma label_eq {P : Log} {e : ByteArray × Digest} {root : Pins} {t p d : ℕ} {a : Digest} (hd : d ≤ 26-t)
    (key : keyAt P t p (root (P ++ [e]) t) d = some (asWord (masked (bits t d) a))) :
    pathLabel root (P ++ [e]) ⟨t,d,p >>> (26-t-d)⟩ = (asWord (masked (bits t d) a)).val := by
  have h : ((p >>> (26-t-d)) * 2^(26-t-d)) >>> (26-t-d) = p >>> (26-t-d) := by
    simp only [Nat.shiftRight_eq_div_pow,Nat.mul_div_cancel _ (by positivity : 0 < 2^(26-t-d))]
  unfold pathLabel
  dsimp only
  rw [List.dropLast_concat]
  rw [key_prefix P _ _ _ _ hd h,key]
  rfl

lemma from_projection {P : Log} {t d j pos : ℕ} (ht : t < 3) (hd : d ≤ 26-t)
    (hj : j < 2^d) (hp : j = pos / 2^(26-t-d))
    (top : topBinding widths (history P)) (clean : pos ∉ affected widths t (history P))
    {e : Entry} (mem : e ∈ history P) (addr : e.address = ⟨t,d,j⟩)
    {a : Digest} (ans : e.answer = asWord a) :
    lookupNode P t d j (asWord (masked (bits t d) a)) = some e := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp mem)
  rw [← asWord_inj (show asWord q.2 = asWord a from ans)]
  exact lookupNode_ok ht hd hj hp top clean (List.mem_filter.mp hq).1 (List.mem_filter.mp hq).2 addr
lemma earlier_high {e f : Entry} {pre later : List Entry} {pos : ℕ}
    (ht : e.address.tree < 3) (hd : 1 ≤ e.address.depth)
    (hl : e.address.depth ≤ 26-e.address.tree)
    (hj : e.address.index < 2^e.address.depth)
    (hp : pos ∈ descendants e.address (height widths e.address.tree))
    (ha : f.address = parent e.address)
    (he : keep (width widths e.address) e.answer =
      keep (width widths e.address) (childLabel e.address f))
    (hf : f ∈ pre) (mem : e ∈ later ++ pre)
    (ok : strong widths (later ++ pre))
    (highw : 224 ≤ width widths e.address) : e ∈ pre := by
  classical
  induction later with
  | nil => exact mem
  | cons z zs ih =>
    rcases List.mem_cons.mp mem with hz|hz
    · subst z
      have old : f ∈ zs ++ pre := List.mem_append_right _ hf
      have hi := highw
      · have fh : high widths f.address := ha.symm ▸ high_parent ht hl hi
        have no := ok.2.resolve_left (by intro h; exact h (.inr hi))
        have he' := congrArg (fun n : ℕ => n % 2^224) he
        have dvd : (2:ℕ)^224 ∣ 2^(width widths e.address) := pow_dvd_pow 2 hi
        simp only [keep,Nat.mod_mod_of_dvd _ dvd] at he'
        exact False.elim (no ((membership hd _ _ _).mpr
          ⟨f,List.mem_filter.mpr ⟨old,decide_eq_true fh⟩,Or.inr ⟨ha,he'.symm⟩⟩))
    · exact ih hz ok.1
lemma visible_high {C D : Log} {t n k pos : ℕ} (ht : t < 3) (hp : pos < 2^(26-t))
    (ok : strong widths (history (C ++ D)))
    (hw : 224 ≤ bits t n)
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
    rw [history_append] at mem ok
    refine earlier_high (e:=e) (f:=f) (pos:=pos) (by rw [addr];exact ht)
      (by rw [addr];change 1 ≤ n;omega) (by rw [addr];change n ≤ 26-t;omega)
      (by rw [addr];exact hj) ?_ ?_ ?_ hf mem ok (by rw [addr]; simpa [bits,hn,width] using hw)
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

end Lvm6.FocusWire.Frozen
