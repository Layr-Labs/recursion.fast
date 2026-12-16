import FocusEarlier
namespace Lvm6.FocusWire.Frozen
open RecursionFast Weighted.Tree HashBits Lvm Lvm.FS Lvm6.CompactB Finset Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000

abbrev Pins := Log → ℕ → Digest
def late (pin : Pins) (L : Log) : Prop :=
  ∃ k ≤ L.length, ∃ e ∈ history (L.drop k), e.answer = asWord (pin (L.take k) e.address.tree)
def guesses (pin : Pins) (L : Log) (q : ByteArray) : Finset Digest :=
  (range (L.length+1)).image fun k => pin (L.take k) (parseAddress q.data.toList).tree

theorem late_step {pin : Pins} {L : Log} {q : ByteArray} {a : Digest}
    (ok : ¬ late pin L) (bad : late pin (L ++ [(q,a)])) : a ∈ guesses pin L q := by
  obtain ⟨k,hk,e,mem,eq⟩ := bad
  have h : k ≤ L.length := by
    by_contra! gt
    rw [List.drop_eq_nil_of_le (by simp;omega)] at mem
    simp [history] at mem
  rw [List.take_append_of_le_length h] at eq
  rw [List.drop_append_of_le_length h,history_append] at mem
  rcases List.mem_append.mp mem with m|m
  · by_cases hr : relevant q
    · simp [history,hr] at m
      subst e
      exact mem_image.mpr ⟨k,mem_range.mpr (by omega),(asWord_inj eq).symm⟩
    · simp [history,hr] at m
  · exact False.elim (ok ⟨k,h,e,m,eq⟩)

theorem root_seen {L : Log} {t pos : ℕ} (ht : t < 3) (hp : pos < 2^(26-t))
    {n k : ℕ} (len : n+k = 26-t) (hn : 0 < n) {a root : Digest} {xs : List Digest}
    (ha : ClimbLog L t (26-t) n k pos a xs root) :
    ∃ f ∈ history L, f.address = ⟨t,0,0⟩ ∧ f.answer = asWord root := by
  induction n generalizing k a xs with
  | zero => omega
  | succ n ih =>
    cases xs with
    | nil => exact False.elim ha
    | cons x xs =>
      obtain ⟨e,he,ea⟩ := ha
      by_cases h : n = 0
      · subst n
        cases xs <;> simp [ClimbLog] at ea
        have j : pos >>> (k+1) = 0 := by
          rw [Nat.shiftRight_eq_div_pow,show k+1=26-t by omega,Nat.div_eq_of_lt hp]
        rw [show 26-t-1-k=0 by omega,j] at he
        have re : relevant (branchInputMchg t 0 0 (pos.testBit k) a x) := by
          cases pos.testBit k <;> simp [relevant,branchInputMchg,
            show ∀ z : Digest, (Lvm.digestBytes z).size = 32 from fun z => z.size_toArray,
            show (header t 0 0 false).size = 5 from rfl]
        exact ⟨_,in_history (found_mem he) re,
          (project_branch ht (by decide : 0 ≤ 26) (by decide : 0 < 2^0) a x e.2 _).1,
          congrArg asWord ea⟩
      · exact ih (by omega : n+(k+1)=26-t) (by omega) ea

theorem pinned_row {C D : Log} {t : ℕ} (ht : t < 3)
    (ok : strong widths (history (C ++ D))) {pin : Pins} (no : ¬late pin (C ++ D))
    {a : Prefix} (hp : a.position < 2^(26-t))
    (clean : a.position ∉ affected widths t (history (C ++ D)))
    (ann : a.current = pin C t)
    (ha : PrefixOk (C ++ D) t (26-t) 256 (26-t) a) :
    readRow C t a.position a.current = some a.row.data.toList := by
  obtain ⟨e,_,he⟩ := ha.2.2
  obtain ⟨f,hf,addr,ans⟩ := root_seen ht hp (Nat.add_zero _) (by omega) he
  rw [history_append] at hf
  rcases List.mem_append.mp hf with later|old
  · apply False.elim
    apply no
    refine ⟨C.length,by simp,f,by simpa using later,?_⟩
    rw [List.take_left,addr,ans,ann]
  · exact frozen_row ht ok hp clean ⟨f,old,addr,ans⟩ ha
def bill (pin : Pins) (L : Log) : ℝ := charge L + if late pin L then 1 else 0
def eps : ℝ := 1024/2^139 + 1/2^160

theorem bill_step (pin : Pins) (L : Log) (q : ByteArray) (hs : L.length < 2^96) :
    (∑ a : Digest, bill pin (L ++ [(q,a)])) ≤ (bill pin L + eps)*2^256 := by
  have step := charge_step L q hs
  have bound : ((guesses pin L q).card : ℝ) ≤ 2^96 := by
    exact_mod_cast (card_image_le.trans (by rw [card_range]; omega) :
       (guesses pin L q).card ≤ 2^96)
  have add (a : Digest) : (if late pin (L ++ [(q,a)]) then (1:ℝ) else 0) ≤
      (if late pin L then 1 else 0) + (if a ∈ guesses pin L q then 1 else 0) := by
    by_cases h : late pin L
    · simp only [h,↓reduceIte]; split <;> split <;> norm_num
    by_cases f : late pin (L ++ [(q,a)])
    · simp [h,f,late_step h f]
    · simp [h,f];split <;> norm_num
  unfold bill
  rw [sum_add_distrib]
  refine (add_le_add step (sum_le_sum (fun a _ => add a))).trans ?_
  rw [sum_add_distrib,sum_const,← sum_filter,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    card_univ,fintype_card_digest,filter_mem_eq_inter,univ_inter]
  push_cast
  unfold eps
  by_cases hr : relevant q <;> simp only [hr,Bool.false_eq_true,↓reduceIte] <;> linarith

def excessPinned (pin : Pins) (L : Log) : Prop :=
  ∃ t < 3, ∃ xs : Finset ℕ, Focus.deltaA t < xs.card ∧ ∀ x ∈ xs,
    ∃ (C D : Log) (a : Prefix), C ++ D = L ∧ a.position = x ∧ a.position < 2^(26-t) ∧
      a.current = pin C t ∧ PrefixOk L t (26-t) 256 (26-t) a ∧
      readRow C t x a.current ≠ some a.row.data.toList

lemma charge_nn (L : Log) (size : L.length ≤ 2^96) : 0 ≤ charge L := by
  obtain ⟨a,b,c⟩ := nonneg_parts (ws:=widths) ((history_len L).trans size)
  exact add_nonneg a (add_nonneg b c)

theorem no_excessPinned (pin : Pins) (L : Log) (size : L.length ≤ 2^96)
    (safe : bill pin L < 1) : ¬ excessPinned pin L := by
  have len := (history_len L).trans size
  unfold bill at safe
  have no : ¬late pin L := by
    intro h
    rw [ite_eq_left h] at safe
    linarith [charge_nn L size]
  rw [ite_eq_right no,add_zero] at safe
  obtain ⟨risk_ok,ok⟩ := sound_parts (ws:=widths) len safe
  rintro ⟨t,ht,xs,hcard,hxs⟩
  have sub : xs ⊆ affected widths t (history L) := by
    intro x hx
    obtain ⟨C,D,a,hlog,ha,hp,known,h1,hne⟩ := hxs x hx
    subst x L
    by_contra clean
    exact hne (pinned_row ht ok no hp clean known h1)
  exact not_lt.mpr ((Finset.card_le_card sub).trans (focus_bound _ t ht len risk_ok)) hcard

theorem pinned_bound (pin : Pins) (ask : Log → Option ByteArray) (m : ℕ) (L : Log)
    (budget : L.length + m ≤ 2^96) :
    rowRisk (excessPinned pin) ask m L ≤ bill pin L + m*eps := by
  have pos : 0 ≤ eps := by unfold eps; positivity
  induction m generalizing L with
  | zero =>
    rw [rowRisk,Nat.cast_zero,zero_mul,add_zero]
    split
    · exact le_of_not_gt fun h => no_excessPinned pin L budget h (by assumption)
    · exact add_nonneg (charge_nn L budget) (by split <;> norm_num)
  | succ m ih =>
    rw [rowRisk]
    split
    · exact le_add_of_le_of_nonneg (le_of_not_gt fun h => no_excessPinned pin L (by omega) h
        (by assumption)) (by positivity)
    · cases hq : ask L with
      | none =>
        have nn : 0 ≤ bill pin L := add_nonneg (charge_nn L (by omega)) (by split <;> norm_num)
        exact add_nonneg nn (by positivity)
      | some q =>
        have step := bill_step pin L q (by omega)
        have next (a : Digest) := ih (L ++ [(q,a)]) (by simp; omega)
        simp only
        rw [div_le_iff₀ (by positivity : (0:ℝ) < 2^256)]
        refine (sum_le_sum (fun a _ => next a)).trans ?_
        rw [sum_add_distrib,sum_const,card_univ,fintype_card_digest,nsmul_eq_mul]
        push_cast
        exact (add_le_add_left step _).trans_eq (by ring)

theorem pinned_security (pin : Pins) (ask : Log → Option ByteArray) (m : ℕ)
    (budget : m ≤ 2^96) : rowRisk (excessPinned pin) ask m [] ≤ m*eps := by
  have emptyCase : charge [] = 0 := empty_total _
  have no : ¬late pin [] := by simp [late,history]
  simpa only [bill,no,↓reduceIte,emptyCase,zero_add] using pinned_bound pin ask m [] (by simpa)
#print axioms pinned_row
#print axioms pinned_security
end
end Lvm6.FocusWire.Frozen
