-- Four-ary query separation and interactive potential.
import BipartiteBridge
import Lvm6Inner4Whir4Ext

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 50000

namespace Lvm6.UnifiedPot

open RecursionFast Lvm Lvm.FS Lvm.Bip LeanVM.Parameters
open Multiproof.TruncatedMerkle (satisfying mem_satisfying)
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Subfield32.Snd (schemeB16 isBH_of_hdr_schemeB16)
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Whir4Ext
open Lvm6.Params17BS
open scoped NNReal ENNReal

/-! ## 1. `FullBad ↔ FullBad4` Equivalence -/

theorem refOffsets_eq_4ary (n : ℕ) : refOffsets n = refOffsets4Ary n := rfl

theorem inWins_iff_inWins4 {v : Digest} {q : ByteArray} : InWins v q ↔ InWins4 v q := Iff.rfl

theorem winHit_iff_winHit4 {L : Log} : WinHit L ↔ WinHit4 L := Iff.rfl

theorem fullBad_iff_fullBad4 {L : Log} : FullBad L ↔ FullBad4 L := Iff.rfl

theorem not_fullBad4_of_not_fullBad {L : Log} (h : ¬ FullBad L) : ¬ FullBad4 L :=
  fun h4 => h (fullBad_iff_fullBad4.mpr h4)

theorem not_fullBad_of_not_fullBad4 {L : Log} (h : ¬ FullBad4 L) : ¬ FullBad L :=
  fun h0 => h (fullBad_iff_fullBad4.mp h0)

/-! ## 2. Strict Disjointness of `schemeB16` (`0x03`) and `VInner4` (`0x02`) Forests -/

private theorem toQ_q0_eq_q0Inner4 (vk : Digest) (P : List UInt8 → VerifierProgram Bool)
    (ok : Digest → List UInt8 → Bool) :
    toQ (schemeB16 vk P ok).q0 = ⟨q0Inner4.toArray⟩ := rfl

private theorem digestBytes_eq_toQ (d : Digest) (b : ByteArray) :
    Lvm.digestBytes d ++ b = toQ (d.toList ++ b.data.toList) := by
  apply ByteArray.ext
  simp only [ByteArray.data_append, Lvm.digestBytes, toQ, Vector.toList, ← Array.toList_append,
    Array.toArray_toList]

private theorem toQ_append_inj {a b : Digest} {xs ys : List UInt8}
    (h : toQ (a.toList ++ xs) = toQ (b.toList ++ ys)) : a = b ∧ xs = ys := by
  have hl : a.toList ++ xs = b.toList ++ ys := by
    have := congrArg (fun ba : ByteArray => ba.data.toList) h
    simpa [toQ] using this
  have hab : a.toList = b.toList := by
    have h1 := congrArg (List.take 32) hl
    simpa [List.take_append_of_le_length] using h1
  have hxy : xs = ys := by
    have h2 := congrArg (List.drop 32) hl
    simpa [List.drop_append_of_le_length] using h2
  refine ⟨Vector.ext fun i hi => ?_, hxy⟩
  have := congrArg (fun l : List UInt8 => l[i]?) hab
  simpa [hi] using this

private theorem idx_eq_of_snd_nodup {L : Log} (hfb : ¬ FullBad L) {i j : ℕ} {qi qj : ByteArray} {a : Digest}
    (hi : L[i]? = some (qi, a)) (hj : L[j]? = some (qj, a)) : i = j ∧ qi = qj := by
  have hnd := nodup_snd_of_not_fullBad hfb
  obtain ⟨hi', hLi⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨hj', hLj⟩ := List.getElem?_eq_some_iff.mp hj
  have hij : i = j := by
    have hfin := (List.nodup_iff_injective_getElem.mp hnd)
      (a₁ := ⟨i, by simp [hi']⟩) (a₂ := ⟨j, by simp [hj']⟩) (by simp [hLi, hLj])
    exact Fin.mk.inj hfin
  subst hij
  rw [hi, Option.some.injEq, Prod.mk.injEq] at hj
  exact ⟨rfl, hj.1⟩

private theorem isNode4_parent_of_ne_seed {L : Log} {j : ℕ} {I : NI4} (hN : IsNode4 L j I) :
    (∃ i0 < j, ∃ a₀ st₀ hdr b x, L[i0]? = some (⟨q0Inner4.toArray⟩, a₀) ∧
      L[j]? = some (Lvm.digestBytes a₀ ++ hdr, st₀) ∧ ValidSeedHdr4 hdr b x) ∨
    (∃ i < j, ∃ I' qi ai suf a, IsNode4 L i I' ∧ L[i]? = some (qi, ai) ∧
      L[j]? = some (Lvm.digestBytes ai ++ suf, a)) := by
  cases hN with
  | seed hi0 hq0 hj _ hv => exact Or.inl ⟨_, hi0, _, _, _, _, _, hq0, hj, hv⟩
  | capStart hI hij hi hj _ _ => exact Or.inr ⟨_, hij, _, _, _, _, _, hI, hi, hj⟩
  | capStep hI hij _ hi hj _ => exact Or.inr ⟨_, hij, _, _, _, _, _, hI, hi, hj⟩
  | capFin hI hij hi hj _ => exact Or.inr ⟨_, hij, _, _, _, _, _, hI, hi, hj⟩
  | child hI hij hi hj _ _ _ => exact Or.inr ⟨_, hij, _, _, _, _, _, hI, hi, hj⟩

/-- Every MCHG Merkle query (`qTag q = 1`) has odd length, hence NEVER creates a `VInner4` node (`IsNode4`)! -/
theorem not_isNode4_of_qTag1 {L : Log} {q : ByteArray} {a : Digest} {I4 : NI4}
    (ht1 : qTag q = 1) (h4 : IsNode4 (L ++ [(q, a)]) L.length I4) : False := by
  obtain ⟨q', _, hq', _, heven⟩ := isNode4_query_even h4
  rw [List.getElem?_append_right le_rfl, Nat.sub_self] at hq'
  simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hq'
  have hqe : q' = q := hq'.1.symm
  subst hqe
  unfold qTag qTagLen at ht1
  split_ifs at ht1 with h0 h1
  · cases ht1
  · rcases h1 with h | h | h | h | h | h | h | h <;> rw [h] at heven <;> omega
  · cases ht1

open Classical in
/-- `VInner4` interactive potential sum (zero when static guards fail). -/
noncomputable def sumT4Opt (L : Log) : ℝ≥0 :=
  if h : StaticOkLeaf4 ∧ StaticOkPure4 then sumT4 h.1 h.2 L else 0

theorem sumT4Opt_nil : sumT4Opt [] = 0 := by
  unfold sumT4Opt; split_ifs <;> simp [sumT4]

theorem sumT4Opt_le_of_no_new {L : Log} {q : ByteArray} {a : Digest}
    (_hfbL : ¬ FullBad L) (hfbA : ¬ FullBad (L ++ [(q, a)])) (hq : q ∉ L.map Prod.fst)
    (hno : ∀ I4, ¬ IsNode4 (L ++ [(q, a)]) L.length I4) :
    sumT4Opt (L ++ [(q, a)]) ≤ sumT4Opt L := by
  classical
  unfold sumT4Opt
  split_ifs with hS
  · have hgood := sumT4_good (hSL := hS.1) (hSP := hS.2) (not_fullBad4_of_not_fullBad hfbA) hq
    have h0 : term4 hS.1 hS.2 (L ++ [(q, a)]) L.length = 0 :=
      term4_of_not_node hS.1 hS.2 fun ⟨I4, hI⟩ => hno I4 hI
    rw [h0, add_zero] at hgood
    exact le_trans le_self_add (le_of_eq hgood)
  · exact le_rfl

open Classical in
theorem sumT4Opt_step (L : Log) (q : ByteArray) (hfbL : ¬ FullBad L) (hq : q ∉ L.map Prod.fst) :
    ∑ a : Digest, (if FullBad (L ++ [(q, a)]) then (0 : ℝ≥0) else sumT4Opt (L ++ [(q, a)])) ≤
      (sumT4Opt L + ε4_nn) * 2 ^ 256 := by
  have hiff : ∀ a, (if FullBad (L ++ [(q, a)]) then (0 : ℝ≥0) else sumT4Opt (L ++ [(q, a)])) =
      (if FullBad4 (L ++ [(q, a)]) then (0 : ℝ≥0) else sumT4Opt (L ++ [(q, a)])) := fun a => by
    simp [fullBad_iff_fullBad4]
  simp_rw [hiff]
  unfold sumT4Opt
  split_ifs with hS
  · exact sumT4_step hS.1 hS.2 L q (not_fullBad4_of_not_fullBad hfbL) hq
  · simp

theorem ε4_plus_fullBad_le :
    ε4_nn + (fullBadCount : ℝ≥0) / 2 ^ 256 ≤ 2047 * (2 : ℝ≥0)⁻¹ ^ 139 := by
  rw [← NNReal.coe_le_coe]
  have hlog : (logCap : ℝ) ≤ (logCapBound : ℝ) := by exact_mod_cast logCap_le_bound
  have hfb : (fullBadCount : ℝ) ≤ 19 * (logCapBound : ℝ) := by unfold fullBadCount; push_cast; linarith
  have hpos : (0 : ℝ) < (2 : ℝ) ^ 256 := by positivity
  have hdiv : (fullBadCount : ℝ) / (2 : ℝ) ^ 256 ≤ 19 * (logCapBound : ℝ) / (2 : ℝ) ^ 256 :=
    div_le_div_of_nonneg_right hfb hpos.le
  have hbound : (ε4_nn : ℝ) + 19 * (logCapBound : ℝ) / (2 : ℝ) ^ 256 ≤ 2047 * (2 : ℝ)⁻¹ ^ 139 := by
    unfold ε4_nn epsIBNum4_120 logCapBound logCapBits; push_cast; norm_num
  push_cast at hbound ⊢; linarith

end Lvm6.UnifiedPot
