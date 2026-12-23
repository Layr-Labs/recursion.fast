-- R15 H19 port of CryptoOps #140 G3R24ChainMachine.
import R15Chain

set_option autoImplicit false
set_option maxRecDepth 5400
set_option maxHeartbeats 1000000

namespace Lvm6.X

open RecursionFast Lvm Lvm.X
open Lvm6.Node.R14 (P17T24)

attribute [local irreducible] msgs24

def tabEnt24 (p : ℕ) : List Word :=
  if p = 0 then [toWord 7, 0, 0, 0] else
    [toWord (32 + (msg24 p).2), toWord (5 + (msg24 p).1 / 8), 0, 0]

def tab24 : List Word := (List.range (nch24 + 1)).flatMap tabEnt24

def chain24 : XIR := chainIR (posL P17T24.piLen) nch24 tab24 sd6

theorem tabEnt24_length (p : ℕ) : (tabEnt24 p).length = 4 := by unfold tabEnt24; split <;> rfl

theorem tab24_length : (tab24).length = 4 * (nch24 + 1) := by
  have h : ∀ n : ℕ, ((List.range n).flatMap (tabEnt24)).length = 4 * n := fun n => by
    rw [List.length_flatMap]
    simp only [tabEnt24_length, List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
    ring
  exact h _

theorem tab24_getD {p k : ℕ} (hp : p ≤ nch24) (hk : k < 4) :
    (tab24).getD (4 * p + k) 0 = (tabEnt24 p).getD k 0 :=
  getD_flatMap4 (tabEnt24) (tabEnt24_length) _ p k (by omega) hk

theorem msg24_ok {p : ℕ} (hp0 : 0 < p) (hpN : p < nch24) :
    (msg24 p).1 % 8 = 0 ∧ (msg24 p).2 % 8 = 0 ∧ (msg24 p).1 + (msg24 p).2 ≤ P17T24.piLen ∧
      32 + (msg24 p).2 ≤ queryCap := by
  have hl : p - 1 < msgs24.length := by simp only [nch24] at hpN; omega
  have h := List.all_eq_true.mp chainStatic24.1 _ (List.getElem_mem hl)
  rw [msg24, List.getD_eq_getElem _ _ hl]
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem msg24_cap (p : ℕ) : 32 + (msg24 p).2 ≤ queryCap := by
  rw [msg24]
  by_cases h : p - 1 < msgs24.length
  · rw [List.getD_eq_getElem _ _ h]
    have h' := List.all_eq_true.mp chainStatic24.1 _ (List.getElem_mem h)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
    exact h'.2
  · rw [List.getD_eq_default _ _ (by omega)]; decide

theorem fsQ24_data {π : Proof} (p : ℕ) (hp0 : 0 < p) (d : Digest) :
    (fsQ24 π p d).data.toList =
      d.toList ++ (π.extract (msg24 p).1 ((msg24 p).1 + (msg24 p).2)).data.toList := by
  rw [fsQ24, ite_eq_right (by omega), ByteArray.data_append, Array.toList_append]
  rfl

/-- Every query after `q₀` carries its state. -/
theorem stateIn_fsQ24 (π : Proof) {p : ℕ} (hp0 : 0 < p) (d : Digest) :
    stateIn (fsQ24 π p d) = some d := by
  have hc := msg24_cap p
  have hd := fsQ24_data (π := π) p hp0 d
  have hz : (fsQ24 π p d).size = 32 + (π.extract (msg24 p).1 ((msg24 p).1 + (msg24 p).2)).size := by
    rw [fsQ24, ite_eq_right (by omega), ByteArray.size_append, digestBytes_size]
  generalize msg24 p = m at hc hd hz
  have he : (π.extract m.1 (m.1 + m.2)).size ≤ m.2 := by
    rw [ByteArray.size_extract]; omega
  generalize fsQ24 π p d = q at hd hz ⊢
  generalize π.extract m.1 (m.1 + m.2) = x at hd hz he
  have hl : q.data.toList.length = q.size := Array.length_toList
  rw [stateIn, ite_eq_left ⟨by omega, by omega⟩]
  refine congrArg some (Vector.ext fun i hi => ?_)
  rw [Vector.getElem_ofFn, List.getD_eq_getElem _ _ (by omega), List.getElem_of_eq hd,
    List.getElem_append_left (by simp; omega), Vector.getElem_toList]

/-- **The table realises the chain's targets** on every proof of the shape's size. -/
theorem tabW24 (c : Digest) (π : Proof) (L : Log) (hs : π.size = P17T24.piLen) :
    Lvm.X.TabW (extractorInput c π L).toArray (fsQ24 π) nch24 tab24 := by
  have hpz := chainStatic24.2.2
  refine ⟨tab24_length, fun p hp0 hpN => ⟨?_, fun hpN' d => ?_⟩⟩
  · rw [tab24_getD hpN (by norm_num), tabEnt24, ite_eq_right (by omega)]
    show (toWord (5 + (msg24 p).1 / 8)).toNat < 2 ^ 62
    have : (msg24 p).1 ≤ P17T24.piLen := by
      by_cases hp : p < nch24
      · have := (msg24_ok hp0 hp).2.2.1; omega
      · have hp' : p - 1 = msgs24.length := by simp only [nch24] at hp hpN; omega
        rw [msg24, List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
    generalize msg24 p = m at this
    rw [toNat_toWord (by omega)]; omega
  · obtain ⟨ho, hl, hol, hq⟩ := msg24_ok hp0 hpN'
    have e0 := tab24_getD hpN (k := 0) (by norm_num)
    have e1 := tab24_getD hpN (k := 1) (by norm_num)
    rw [Nat.add_zero] at e0
    rw [e0, e1, tabEnt24, ite_eq_right (by omega)]
    have hz : (fsQ24 π p d).size = 32 + (msg24 p).2 := by
      rw [fsQ24, ite_eq_right (by omega), ByteArray.size_append, extract_size π (by omega), digestBytes_size]
    refine ⟨by rw [hz]; rfl, by rw [hz]; omega, fun j hj => ?_⟩
    rw [hz] at hj
    rw [fsQ24_data p hp0, packBytes_appendK _ _ (k := 4) (by simp)]
    show _ = if j < 4 then _ else (extractorInput c π L).toArray.getD
      ((toWord (5 + (msg24 p).1 / 8)).toNat + (j - 4)) 0
    split_ifs with h4
    · rfl
    · generalize msg24 p = m at ho hl hol hj ⊢
      obtain ⟨a, ha⟩ : ∃ a, m.1 = 8 * a := ⟨m.1 / 8, by omega⟩
      obtain ⟨n, hn⟩ : ∃ n, m.2 = 8 * n := ⟨m.2 / 8, by omega⟩
      rw [ha, hn] at hol ⊢
      rw [hn] at hj
      rw [toNat_toWord (by omega), getD_toArray,
        show 5 + 8 * a / 8 + (j - 4) = 5 + (a + (j - 4)) by omega,
        tape_getD_proof c π L (by rw [hs]; omega), ← List.getD_eq_getElem _ 0,
        extract_words π (by rw [hs]; omega) (by omega)]

/-! ## The scan at a shape -/

/-- **`chain24_sem`**: on a proof of the shape's size and a log with no state hit, the scan's answers at
`ansB + 4p` are the first-match chain's; the heap outside `[chB, chEnd)` is kept. -/
theorem chain24_sem (c : Digest) (π : Proof) (L : Log)
    (hs : π.size = P17T24.piLen) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64)
    (hS : ¬ StateHit L) (s : St) (hM : Inv s.M) (hsz : chEnd ≤ s.M.size) :
    (∀ p < nch24, ∀ a, fmAns (fsQ24 π) zeroDL L p = some a → ∀ m < 4,
      rd (semXIR (extractorInput c π L).toArray (chain24) s).M (ansB + 4 * p + m) =
        (packBytes a.toList).getD m 0) ∧
    (∀ y, regs ≤ y → (y < chB ∨ chEnd ≤ y) →
      rd (semXIR (extractorInput c π L).toArray (chain24) s).M y = rd s.M y) := by
  have hT : ∀ p d, 0 < p → stateIn (fsQ24 π p d) = some d := fun p d hp0 => stateIn_fsQ24 π hp0 d
  obtain ⟨-, hans, hheap⟩ := chainIR_sem (pL := posL (P17T24.piLen)) c π L (hs_posL hs) hq ht (N := nch24)
    chainStatic24.2.1 (tabW24 c π L hs) (seedOK_sd6 _) (st₀ := zeroDL) (by rfl) s hM hsz
  refine ⟨fun p hpN a ha m hm => ?_, hheap⟩
  have hsc := scanC_answers (N := nch24) (st₀ := zeroDL) hT hS hpN
  rw [ha] at hsc
  have hlen := (scanC_fm (N := nch24) (st₀ := zeroDL) (L := L) (T := fsQ24 π) hT hS).1
  have hpl : p < (scanC (fsQ24 π) (nch24) zeroDL L).1 := by
    rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hsc).1
  have hg : (scanC (fsQ24 π) (nch24) zeroDL L).2.2.getD p default = a := by
    rw [List.getD_eq_getElem?_getD, hsc, Option.getD_some]
  rw [chain24, hans p hpl m hm, hg]

theorem cost_chain24 (t : ℕ) :
    cost (chain24) t = 34 + 36 * (nch24 + 1) + cost sd6 t + t / 5 * 24 + t * 168 := by
  rw [chain24, cost_chainIR, tab24_length]; ring

#print axioms tabW24
#print axioms chain24_sem
#print axioms cost_chain24

end Lvm6.X
