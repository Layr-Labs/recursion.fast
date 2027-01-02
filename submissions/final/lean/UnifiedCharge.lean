import UnifiedSeparation
import PackedBundle0343

namespace Packed674.FiatShamir
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 Lvm6.UnifiedPot
open Lvm6.Inner4Ary.Asm
open Lvm6.Inner4Ary.Whir4Ext
open Packed674.Machine (clean maskRate mask_min MaskLaw)
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem quiet_short (L : Log) (q : ByteArray) (short : q.size < 32) : Quiet L q := by
  intro a I hi
  obtain ⟨q',_,he,hge⟩ := isNode4_query_ge32 hi
  simp only [List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero,
    Option.some.injEq,Prod.mk.injEq] at he
  rw [← he.1] at hge
  exact Nat.not_le.mpr short hge

theorem quiet_odd (L : Log) (q : ByteArray) (odd : q.size % 2 = 1) : Quiet L q := by
  intro a I hi
  obtain ⟨q',_,he,_,even⟩ := isNode4_query_even hi
  simp only [List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero,
    Option.some.injEq,Prod.mk.injEq] at he
  rw [← he.1,odd] at even
  contradiction

theorem quiet_terminal {L : Log} (hf : ¬ FullBad L) {q : ByteArray}
    (chain : Machine.Chain L q) : Quiet L q :=
  quiet_of_path hf (terminal_path chain) (by decide)

theorem quiet_first (q : ByteArray) : Quiet [] q := by
  intro a I hi
  obtain ⟨_,_,_,p⟩ := transcript_path hi le_rfl
  cases p with
  | seed h _ | next _ h _ => simp at h

theorem no_charge {L : Log} {q : ByteArray} (hf : ¬ FullBad L)
    (fresh : q ∉ L.map Prod.fst) (quiet : Quiet L q) :
    ∑ a : Digest, clean jointPotential (L ++ [(q,a)]) ≤ jointPotential L * 2^256 := by
  calc
    _ ≤ ∑ _ : Digest, jointPotential L := by
      refine Finset.sum_le_sum fun a _ => ?_
      unfold clean
      split
      · exact zero_le
      next good =>
        have hb := not_fullBad4_of_not_fullBad good
        unfold jointPotential Transcript.potential
        rw [ite_eq_right hb,ite_eq_right (not_fullBad4_of_not_fullBad hf)]
        split_ifs with h
        · have step := Transcript.sumT4_good terminalFormat h.1 h.2 hb fresh
          have last := Transcript.term4_of_not_node terminalFormat h.1 h.2 (L := L ++ [(q,a)]) (j := L.length)
            (fun ⟨n,hn⟩ => quiet a n hn)
          rw [last,add_zero] at step
          exact le_trans le_self_add (le_of_eq step)
        · exact le_rfl
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,fintype_card_digest,nsmul_eq_mul,
        Nat.cast_pow,Nat.cast_ofNat,mul_comm]

/-- At a unified transcript query the terminal must have zero drift.
    The existing terminal law already bounds every other query. -/
def TerminalSeparate (f : Log → ℝ≥0) : Prop :=
  ∀ L q, L.length < logCap → ¬ FullBad L → f L < 1 → q ∉ L.map Prod.fst →
    ¬ Quiet L q → ∑ a : Digest, clean f (L ++ [(q,a)]) ≤ f L * 2^256

def combined (f : Log → ℝ≥0) (L : Log) := f L + jointPotential L

theorem combine {f : Log → ℝ≥0} (law : MaskLaw f) (sep : TerminalSeparate f) :
    MaskLaw (combined f) where
  empty := by rw [combined,law.empty,jointPotential_empty,zero_add]
  step := by
    intro L q hl hf small fresh
    have left : f L < 1 := lt_of_le_of_lt le_self_add small
    have right : jointPotential L < 1 := lt_of_le_of_lt le_add_self small
    have eq (M : Log) : clean (combined f) M = clean f M + clean jointPotential M := by
      unfold clean combined; split <;> simp
    simp_rw [eq]
    rw [Finset.sum_add_distrib,combined]
    by_cases quiet : Quiet L q
    · refine (add_le_add (law.step L q hl hf left fresh) (no_charge hf fresh quiet)).trans ?_
      rw [← add_mul,add_right_comm]
    · have old := (exclusive hf q).resolve_right quiet
      have step := jointPotential_step L q hl (not_fullBad4_of_not_fullBad hf) right fresh
      have price : ∑ a : Digest, clean jointPotential (L ++ [(q,a)]) ≤
          (jointPotential L + maskRate L) * 2^256 := by
        refine le_trans (Finset.sum_le_sum fun a _ => ?_) (step.trans
          (mul_le_mul_of_nonneg_right (add_le_add le_rfl (mask_min L)) zero_le))
        unfold clean; split
        · exact zero_le
        · exact le_rfl
      rw [ite_eq_left old,add_assoc,add_mul]
      exact add_le_add (sep L q hl hf left fresh quiet) price

end
end Packed674.FiatShamir
