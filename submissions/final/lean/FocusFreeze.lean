import FocusRead
namespace Lvm6.FocusWire.Frozen
noncomputable section
open Classical Weighted Weighted.Tree HashBits Finset
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
variable {ws : Table} {l : List Entry}
def strong (ws : Table) : List Entry → Prop
  | [] => True
  | e :: l => strong ws l ∧ (¬ high ws e.address ∨
      keep 224 e.answer ∉ targets e.address 224 (tops ws l))
def fee (ws : Table) (l : List Entry) : ℝ := if strong ws l then 0 else 1
def total (ws : Table) (l : List Entry) := risk ws l + (fee ws l + balance (tops ws l).length)

lemma top_cons (e : Entry) (h : topBinding ws l)
    (ok : ¬ high ws e.address ∨ keep 224 e.answer ∉ targets e.address 224 (tops ws l)) :
    topBinding ws (e::l) := by
  have no : ∀ z ∈ l, z.address = e.address → e.address.depth = 0 ∨ 224 ≤ width ws e.address →
      keep 224 e.answer ≠ keep 224 z.answer := by
    intro z hz hzv hv eq
    rcases ok with hs|hn
    · exact hs hv
    · exact hn (List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨z, List.mem_filter.mpr ⟨hz,decide_eq_true (by rw [hzv]; exact hv)⟩,by simp [expose,hzv,eq]⟩))
  intro v ht f hf g hg af ag eq
  rcases List.mem_cons.mp hf with rfl|hf'
  · rcases List.mem_cons.mp hg with rfl|hg'
    · rfl
    · subst v
      exact absurd (top_eq ht eq) (no g hg' ag ht)
  rcases List.mem_cons.mp hg with rfl|hg'
  · subst v
    exact absurd (top_eq ht eq.symm) (no f hf' ag.symm (by rw [ag]; exact ht))
  exact h v ht f hf' g hg' af ag eq

lemma fee_step (e : Entry) (l : List Entry) :
    (∑ a : Word, fee ws ({e with answer := a}::l)) ≤
      2^256 * (fee ws l + if high ws e.address then ((tops ws l).length:ℝ)/2^224 else 0) := by
  have stay (a : Word) (h : ¬ high ws e.address ∨ keep 224 a ∉ targets e.address 224 (tops ws l)) :
      fee ws ({e with answer := a}::l) ≤ fee ws l := by
    unfold fee
    by_cases ht : strong ws l
    · rw [ite_eq_left ht,ite_eq_left (show strong ws ({e with answer := a}::l) from ⟨ht,h⟩)]
    · rw [ite_eq_right ht]
      split <;> norm_num
  by_cases ha : ¬ high ws e.address
  · rw [ite_eq_right ha,add_zero]
    refine (sum_le_sum (fun a _ => stay a (.inl ha))).trans_eq ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    norm_num
  rw [ite_eq_left (not_not.mp ha)]
  have bound : (targets e.address 224 (tops ws l)).card ≤ (tops ws l).length :=
    target_count _ _
  have hc : ((hits 224 (targets e.address 224 (tops ws l))).card:ℝ) * 2^224 ≤ ((tops ws l).length:ℝ)*2^256 := by
    exact_mod_cast (hit_card (by decide : 224 ≤ 256) (targets e.address 224 (tops ws l)) bound)
  calc
    _ ≤ ∑ a : Word, (fee ws l + if keep 224 a ∈ targets e.address 224 (tops ws l) then 1 else 0) := by
      apply sum_le_sum
      intro a _
      split
      · unfold fee
        split <;> split <;> norm_num
      · rw [add_zero]
        exact stay a (.inr (by assumption))
    _ = 2^256 * fee ws l + ((hits 224 (targets e.address 224 (tops ws l))).card:ℝ) := by
      rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
      rw [card_univ,Fintype.card_fin]
      push_cast
      unfold hits
      ring
    _ ≤ _ := by
      rw [mul_add,mul_div_assoc' ]
      apply add_le_add_right
      rw [le_div_iff₀ (by positivity),mul_comm (2^256:ℝ)]
      exact hc


lemma strong_top (h : strong ws l) : topBinding ws l := by
  induction l with
  | nil => simp [topBinding]
  | cons e l ih => exact top_cons e (ih h.1) h.2

lemma total_step (e : Entry) (hs : l.length < 2^96) :
    (∑ a : Word, total ws ({e with answer := a} :: l)) ≤
      2^256 * (total ws l + if high ws e.address then 1024/2^139 else
        if (action ws e.address l).isSome then 257/2^139 else 0) := by
  unfold total
  have hlen (a : Word) : (tops ws ({e with answer := a}::l)).length =
      if high ws e.address then (tops ws l).length + 1 else (tops ws l).length := by
    by_cases h : high ws e.address <;> simp [tops,h]
  simp_rw [hlen]
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  refine (add_le_add (step l e hs) (add_le_add (fee_step e l) le_rfl)).trans ?_
  by_cases h : high ws e.address
  · rw [ite_eq_left h,ite_eq_left h,ite_eq_left h,exclusive h]
    simp only [Option.isSome_none,Bool.false_eq_true,↓reduceIte]
    linarith [balance_step (tops ws l).length]
  · rw [ite_eq_right h,ite_eq_right h,ite_eq_right h]
    exact le_of_eq (by ring)

lemma nonneg_parts (hs : l.length ≤ 2^96) :
    0 ≤ risk ws l ∧ 0 ≤ fee ws l ∧ 0 ≤ balance (tops ws l).length := by
  refine ⟨potNonneg (creditOne _) _, ?_, ?_⟩
  · unfold fee
    split <;> norm_num
  · have h : (tops ws l).length ≤ 2^96 := (List.length_filter_le ..).trans hs
    have hh : ((tops ws l).length:ℝ) ≤ N := by unfold N; exact_mod_cast h
    exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hh)) (by positivity)

lemma sound_parts (hs : l.length ≤ 2^96) (safe : total ws l < 1) :
    risk ws l < 1 ∧ strong ws l := by
  obtain ⟨a,b,c⟩ := nonneg_parts (ws:=ws) hs
  unfold total at safe
  refine ⟨by linarith, ?_⟩
  by_contra h
  rw [fee,ite_eq_right h] at safe
  linarith

lemma empty_total (ws : Table) : total ws [] = 0 := by
  have ht : topBinding ws [] := by simp [topBinding]
  simp [total,fee,strong,balance,tops,risk,charged,logCredit,credit,potZero]

open RecursionFast
def charge (L : Log) : ℝ := total widths (history L)

theorem charge_step (L : Log) (q : ByteArray) (hs : L.length < 2^96) :
    (∑ a : Digest, charge (L ++ [(q,a)])) ≤
      (charge L + (if relevant q then 1024/2^139 else 0))*2^256 := by
  by_cases hr : relevant q
  · let e := project (q,default)
    have extend (a : Digest) : history (L ++ [(q,a)]) =
        {e with answer := digestWord a} :: history L := by
      simp only [history,List.filter_append,List.filter_cons,hr,↓reduceIte,List.filter_nil,
        List.map_append,List.map_cons,List.map_nil,List.reverse_append,List.reverse_cons,
        List.reverse_nil,List.nil_append,List.singleton_append]
      rfl
    have step := total_step (ws:=widths) (l:=history L) e (lt_of_le_of_lt (history_len L) hs)
    simp only [charge,extend,hr,↓reduceIte]
    rw [Equiv.sum_comp digestWord (fun a => total widths ({e with answer := a} :: history L)),mul_comm]
    refine step.trans (mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (by positivity))
    split
    · exact le_rfl
    · split <;> norm_num
  · have stay (a : Digest) : history (L ++ [(q,a)]) = history L := by
      simp [history,hr]
    simp only [charge,stay,hr,sum_const,card_univ,fintype_card_digest,nsmul_eq_mul]
    push_cast
    exact le_of_eq (by ring)
#print axioms charge_step

theorem row_bound (bad : Log → Prop) (ok : ∀ L : Log, L.length ≤ 2^96 → charge L < 1 → ¬bad L)
    (ask : Log → Option ByteArray) (m : ℕ) (L : Log)
    (budget : L.length + m ≤ 2^96) :
    rowRisk bad ask m L ≤ charge L + m*(1024/2^139) := by
  induction m generalizing L with
  | zero =>
    rw [rowRisk,Nat.cast_zero,zero_mul,add_zero]
    split
    · exact le_of_not_gt fun h => ok L budget h (by assumption)
    · obtain ⟨a,b,c⟩ := nonneg_parts (ws:=widths) (l:=history L) ((history_len L).trans budget)
      exact add_nonneg a (add_nonneg b c)
  | succ m ih =>
    rw [rowRisk]
    split
    · exact le_add_of_le_of_nonneg (le_of_not_gt fun h => ok L (by omega) h
        (by assumption)) (by positivity)
    · cases hq : ask L with
      | none =>
        obtain ⟨a,b,c⟩ := nonneg_parts (ws:=widths) (l:=history L)
          ((history_len L).trans (by omega))
        exact add_nonneg (add_nonneg a (add_nonneg b c)) (by positivity)
      | some q =>
        have step := charge_step L q (by omega)
        have next (a : Digest) := ih (L ++ [(q,a)]) (by simp; omega)
        simp only
        rw [div_le_iff₀ (by positivity : (0:ℝ) < 2^256)]
        refine (sum_le_sum (fun a _ => next a)).trans ?_
        rw [sum_add_distrib,sum_const,card_univ,fintype_card_digest,nsmul_eq_mul]
        push_cast
        refine (add_le_add_left step _).trans ?_
        split
        · exact le_of_eq (by ring)
        · linarith


#print axioms row_bound
end
end Lvm6.FocusWire.Frozen
