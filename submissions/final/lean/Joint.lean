import Openings

/-!
The 224-bit band and root are part of the same adaptive experiment.
They get 1024 units while a charged query gets only 257, leaving the
remainder available for the separate retrospective part of the protocol.
-/
namespace Weighted.Tree
noncomputable section
open Classical HashBits Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
variable {ws : Table} {l : List Entry}

def high (ws : Table) (v : Address) := v.depth = 0 ∨ 224 ≤ width ws v
def tops (ws : Table) (l : List Entry) := l.filter fun e => decide (high ws e.address)
def topSet (ws : Table) (l : List Entry) := ((tops ws l).map fun e => keep 224 e.answer).toFinset
def balance (s : ℕ) : ℝ := s * (N-s) / 2^225
def fee (ws : Table) (l : List Entry) : ℝ := if topBinding ws l then 0 else 1
def total (ws : Table) (l : List Entry) := risk ws l + (fee ws l + balance (tops ws l).length)

lemma top_eq {e f : Entry} {v : Address} (h : v.depth = 0 ∨ 224 ≤ width ws v)
    (he : label ws v e = label ws v f) : keep 224 e.answer = keep 224 f.answer := by
  by_cases hd : v.depth = 0
  · simp only [label,hd,↓reduceIte] at he
    exact congrArg (fun x : ℕ => x % 2^224) he
  have hp : (2:ℕ)^224 ∣ 2^(width ws v) := pow_dvd_pow 2 (h.resolve_left hd)
  simp only [label,hd,↓reduceIte,keep] at he
  have hh := congrArg (fun t : ℕ => t % 2^224) he
  simpa only [Nat.mod_mod_of_dvd _ hp,keep] using hh

lemma exclusive {v : Address} (h : v.depth = 0 ∨ 224 ≤ width ws v) :
    action ws v l = none := by
  unfold action
  split
  · omega
  · rfl

lemma top_cons (e : Entry) (h : topBinding ws l)
    (ok : ¬ high ws e.address ∨ keep 224 e.answer ∉ topSet ws l) :
    topBinding ws (e::l) := by
  have no : ∀ z ∈ l, z.address = e.address → e.address.depth = 0 ∨ 224 ≤ width ws e.address →
      keep 224 e.answer ≠ keep 224 z.answer := by
    intro z hz hzv hv eq
    rcases ok with hs|hn
    · exact hs hv
    · exact hn (List.mem_toFinset.mpr (List.mem_map.mpr ⟨z, List.mem_filter.mpr ⟨hz,decide_eq_true (by rw [hzv]; exact hv)⟩,eq.symm⟩))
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
  have stay (a : Word) (h : ¬ high ws e.address ∨ keep 224 a ∉ topSet ws l) :
      fee ws ({e with answer := a}::l) ≤ fee ws l := by
    unfold fee
    by_cases ht : topBinding ws l
    · rw [ite_eq_left ht,ite_eq_left (top_cons _ ht h)]
    · rw [ite_eq_right ht]
      split <;> norm_num
  by_cases ha : ¬ high ws e.address
  · rw [ite_eq_right ha,add_zero]
    refine (sum_le_sum (fun a _ => stay a (.inl ha))).trans_eq ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    norm_num
  rw [ite_eq_left (not_not.mp ha)]
  have bound : (topSet ws l).card ≤ (tops ws l).length :=
    (List.toFinset_card_le _).trans (le_of_eq (List.length_map ..))
  have hc : ((hits 224 (topSet ws l)).card:ℝ) * 2^224 ≤ ((tops ws l).length:ℝ)*2^256 := by
    exact_mod_cast (hit_card (by decide : 224 ≤ 256) (topSet ws l) bound)
  calc
    _ ≤ ∑ a : Word, (fee ws l + if keep 224 a ∈ topSet ws l then 1 else 0) := by
      apply sum_le_sum
      intro a _
      split
      · unfold fee
        split <;> split <;> norm_num
      · rw [add_zero]
        exact stay a (.inr (by assumption))
    _ = 2^256 * fee ws l + ((hits 224 (topSet ws l)).card:ℝ) := by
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

lemma balance_step (s : ℕ) :
    (s:ℝ)/2^224 + balance (s+1) ≤ balance s + 1024/2^139 := by
  unfold balance N
  push_cast
  linarith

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
    risk ws l < 1 ∧ topBinding ws l := by
  obtain ⟨a,b,c⟩ := nonneg_parts (ws:=ws) hs
  unfold total at safe
  refine ⟨by linarith, ?_⟩
  by_contra h
  rw [fee,ite_eq_right h] at safe
  linarith

/-- A strategy selects each fresh oracle input, or stops. The answer field
of the selected entry is discarded and replaced by an independent word. -/
abbrev Strategy := List Entry → Option Entry
def ever (p : Strategy) (bad : List Entry → Prop) : ℕ → List Entry → ℝ
  | 0, l => if bad l then 1 else 0
  | m+1, l =>
    if bad l then 1 else
    match p l with
    | none => 0
    | some e => (∑ a : Word, ever p bad m ({e with answer := a}::l)) / 2^256

lemma adversary (p : Strategy) (bad : List Entry → Prop)
    (ok : ∀ l : List Entry, l.length ≤ 2^96 → total ws l < 1 → ¬bad l)
    (m : ℕ) (budget : l.length + m ≤ 2^96) :
    ever p bad m l ≤ total ws l + m*(1024/2^139) := by
  induction m generalizing l with
  | zero =>
    rw [ever,Nat.cast_zero,zero_mul,add_zero]
    split
    · by_contra! lt
      exact ok l budget lt (by assumption)
    · obtain ⟨a,b,c⟩ := nonneg_parts (ws:=ws) (l:=l) (by omega)
      exact add_nonneg a (add_nonneg b c)
  | succ m ih =>
    rw [ever]
    split
    · exact le_add_of_le_of_nonneg (le_of_not_gt (fun h => ok l (by omega) h (by assumption)))
        (by positivity)
    · cases he : p l with
      | none =>
        obtain ⟨a,b,c⟩ := nonneg_parts (ws:=ws) (l:=l) (by omega)
        exact add_nonneg (add_nonneg a (add_nonneg b c)) (by positivity)
      | some e =>
        have hstep := total_step (ws:=ws) (l:=l) e (by omega)
        have hle : ∀ a : Word, ever p bad m ({e with answer := a}::l) ≤
            total ws ({e with answer := a}::l) + m*(1024/2^139) :=
          fun a => ih (l:={e with answer := a}::l) (by simp only [List.length_cons]; omega)
        simp only
        rw [div_le_iff₀ (by positivity : (0:ℝ) < 2^256)]
        refine (sum_le_sum (fun a _ => hle a)).trans ?_
        rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
        push_cast
        refine (add_le_add_left hstep _).trans ?_
        split
        · exact le_of_eq (by ring)
        · split <;> linarith

def tooMany (ws : Table) (delta : ℕ → ℕ) (l : List Entry) : Prop :=
  ∃ i < 3, ∃ xs : Finset ℕ, delta i < xs.card ∧ ∀ x ∈ xs, conflicts ws i l x

lemma empty_total (ws : Table) : total ws [] = 0 := by
  have ht : topBinding ws [] := by simp [topBinding]
  simp [total,fee,ht,balance,tops,risk,charged,logCredit,credit,potZero]

open Lvm6.Focus in
theorem focus_security (p : Strategy) (m : ℕ) (hm : m ≤ 2^96) :
    ever p (tooMany mchgBitsList deltaA) m [] ≤ m*(1024/2^139) := by
  rw [← zero_add ((m:ℝ)*_), ← empty_total mchgBitsList]
  refine adversary p _ ?_ m (by simpa using hm)
  intro l hs ht hbad
  obtain ⟨safe,top⟩ := sound_parts hs ht
  obtain ⟨i,hi,xs,hcard,h⟩ := hbad
  exact not_lt.mpr (focus_conflicts l i hi hs safe top xs h) hcard

open Lvm6.Dense in
theorem dense_security (p : Strategy) (m : ℕ) (hm : m ≤ 2^96) :
    ever p (tooMany mchgBitsList deltaA) m [] ≤ m*(1024/2^139) := by
  rw [← zero_add ((m:ℝ)*_), ← empty_total mchgBitsList]
  refine adversary p _ ?_ m (by simpa using hm)
  intro l hs ht hbad
  obtain ⟨safe,top⟩ := sound_parts hs ht
  obtain ⟨i,hi,xs,hcard,h⟩ := hbad
  exact not_lt.mpr (dense_conflicts l i hi hs safe top xs h) hcard
#print axioms total_step
#print axioms focus_security
#print axioms dense_security
end
end Weighted.Tree
