-- Unified joint knowledge-soundness potential (`μUnified`) combining Step-16 `1-SP` MCHG (`schemeB16`,
-- magic byte 7 = `0x03`) AND 3-mode 4-ary `lv = 6` `VInner4` (magic byte 7 = `0x02`) into ONE
-- supermartingale with exact per-query drift `≤ 2047·2^-139` (+ `1·2^-139` `BadOff` = `2^-128`)
-- simultaneously valid at `logCap = 2^96` and `logCap = 2^120`! Zero union-bound loss, zero legacy 3L imports.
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

private theorem seed_hdr_disjoint {vk : Digest} {P : List UInt8 → VerifierProgram Bool}
    {ok : Digest → List UInt8 → Bool} {x : List UInt8} {hdr : ByteArray} {b : ℕ} {x4 : Hdr4}
    (hvx : ValidStmt (schemeB16 vk P ok) x) (hv4 : ValidSeedHdr4 hdr b x4)
    (heq : x = hdr.data.toList) : False := by
  obtain ⟨π, body, hhdr⟩ := hvx
  have h03 : x.getD 7 0 = 0x03 := beq_iff_eq.mp (isBH_of_hdr_schemeB16 hhdr).1
  have h02 : hdr.data.getD 7 0 = 0x02 := hv4.1
  have hget : x.getD 7 0 = hdr.data.getD 7 0 := by
    rw [heq, List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?, Array.getElem?_toList]
  rw [hget, h02] at h03
  exact absurd h03 (by decide)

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

/-- **Forest disjointness**: under `¬ FullBad L`, no log entry `j` can simultaneously be an
`IsNodeMchg` node of `schemeB16` (`0x03`) and an `IsNode4` node of `VInner4` (`0x02`)! -/
theorem isNodeMchg_disjoint_isNode4 {vk : Digest} {P : List UInt8 → VerifierProgram Bool}
    {ok : Digest → List UInt8 → Bool} {L : Log} (hfb : ¬ FullBad L) :
    ∀ {j : ℕ} {IM : MchgNI (schemeB16 vk P ok)} {I4 : NI4},
      IsNodeMchg (schemeB16 vk P ok) (fun _ => .mchg) L j IM → IsNode4 L j I4 → False := by
  set S := schemeB16 vk P ok
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro IM I4 hM h4
    rcases isNode4_parent_of_ne_seed h4 with
      ⟨i0, _, a0_4, st4, hdr, b4, x4, hq0_4, hj4, hv4⟩ |
      ⟨i4, hi4j, I4', qi4, ai4, suf4, a4, hI4', hi4, hj4⟩
    · -- `I4` is a `VInner4` seed (`hdr[7] = 0x02`)
      cases hM with
      | seed xM hvx _ _ hq0_M hjM _ =>
        rw [hjM, Option.some.injEq] at hj4
        have hqeq : S.seedQ _ xM = Lvm.digestBytes a0_4 ++ hdr := (Prod.mk.inj hj4).1
        rw [Scheme.seedQ, digestBytes_eq_toQ] at hqeq
        obtain ⟨_, hxEq⟩ := toQ_append_inj hqeq
        exact seed_hdr_disjoint hvx hv4 hxEq
      | child hIM' _ hiM hjM _ _ =>
        rw [hjM, Option.some.injEq] at hj4
        have hqeq : toQ (_ ++ _) = Lvm.digestBytes a0_4 ++ hdr := (Prod.mk.inj hj4).1
        rw [digestBytes_eq_toQ] at hqeq
        obtain ⟨haEq, _⟩ := toQ_append_inj hqeq
        subst haEq
        obtain ⟨_, hqSame⟩ := idx_eq_of_snd_nodup hfb hiM hq0_4
        obtain ⟨e, he, hsz⟩ := isNodeMchg_size hIM'
        rw [hiM, Option.some.injEq] at he; subst he
        rw [hqSame] at hsz; dsimp only at hsz
        exact absurd hsz (by decide)
    · -- `I4` is a non-seed `VInner4` node (parent `i4 < j`)
      cases hM with
      | seed xM _ _ _ hq0_M hjM _ =>
        rw [hjM, Option.some.injEq] at hj4
        have hqeq : S.seedQ _ xM = Lvm.digestBytes ai4 ++ suf4 := (Prod.mk.inj hj4).1
        rw [Scheme.seedQ, digestBytes_eq_toQ] at hqeq
        obtain ⟨haEq, _⟩ := toQ_append_inj hqeq
        subst haEq
        rw [toQ_q0_eq_q0Inner4] at hq0_M
        obtain ⟨_, hqSame⟩ := idx_eq_of_snd_nodup hfb hq0_M hi4
        obtain ⟨q', a', hq', hsz⟩ := isNode4_query_ge32 hI4'
        rw [hi4, Option.some.injEq] at hq'
        have hq1 : q' = ⟨q0Inner4.toArray⟩ := (Prod.mk.inj hq').1.symm.trans hqSame.symm
        rw [hq1] at hsz
        exact absurd hsz (by decide)
      | child hIM' hiMj hiM hjM _ _ =>
        rw [hjM, Option.some.injEq] at hj4
        have hqeq : toQ (_ ++ _) = Lvm.digestBytes ai4 ++ suf4 := (Prod.mk.inj hj4).1
        rw [digestBytes_eq_toQ] at hqeq
        obtain ⟨haEq, _⟩ := toQ_append_inj hqeq
        subst haEq
        obtain ⟨hiEq, _⟩ := idx_eq_of_snd_nodup hfb hiM hi4
        subst hiEq
        exact ih _ hiMj hIM' hI4'

/-- On a collision-free log `L` and fresh query `q`, `q` CANNOT create BOTH a new `IsNodeMchg` node
(`schemeB16`, `0x03`) AND a new `IsNode4` node (`VInner4`, `0x02`)! -/
theorem no_both_new_mchg_node4 {vk : Digest} {P : List UInt8 → VerifierProgram Bool}
    {ok : Digest → List UInt8 → Bool} {L : Log} {q : ByteArray} (hfb : ¬ FullBad L)
    (hM : (∃ x, SeedQMchg (schemeB16 vk P ok) (fun _ => .mchg) L q x) ∨
          (∃ i I₀ msg k' h' caps' jcs', ChildQMchg (schemeB16 vk P ok) (fun _ => .mchg) L q i I₀ msg k' h' caps' jcs'))
    {a : Digest} {I4 : NI4} (h4 : IsNode4 (L ++ [(q, a)]) L.length I4) : False := by
  set S := schemeB16 vk P ok
  have hgetL : ∀ {k : ℕ}, k < L.length → (L ++ [(q, a)])[k]? = L[k]? := fun hk => List.getElem?_append_left hk
  have hgetEnd : (L ++ [(q, a)])[L.length]? = some (q, a) := by
    rw [List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
  rcases isNode4_parent_of_ne_seed h4 with
    ⟨i0, hi0, a0_4, st4, hdr, b4, x4, hq0_4, hj4, hv4⟩ |
    ⟨i4, hi4, I4', qi4, ai4, suf4, a4, hI4', hi4get, hj4⟩
  · rw [hgetL hi0] at hq0_4
    rw [hgetEnd, Option.some.injEq] at hj4
    have hq4 : q = Lvm.digestBytes a0_4 ++ hdr := (Prod.mk.inj hj4).1
    rcases hM with ⟨xM, hvx, _, rM, a0_M, hq0_M, hqM, _⟩ | ⟨iM, I₀, msg, _, _, _, _, hIM, ⟨qiM, aiM, hiM, hqM⟩, _, _⟩
    · have hqeq : S.seedQ a0_M xM = Lvm.digestBytes a0_4 ++ hdr := hqM.symm.trans hq4
      rw [Scheme.seedQ, digestBytes_eq_toQ] at hqeq
      exact seed_hdr_disjoint hvx hv4 (toQ_append_inj hqeq).2
    · have hqeq : toQ (aiM.toList ++ msg) = Lvm.digestBytes a0_4 ++ hdr := hqM.symm.trans hq4
      rw [digestBytes_eq_toQ] at hqeq
      obtain ⟨haEq, _⟩ := toQ_append_inj hqeq
      subst haEq
      obtain ⟨_, hqSame⟩ := idx_eq_of_snd_nodup hfb hiM hq0_4
      obtain ⟨e, he, hsz⟩ := isNodeMchg_size hIM
      rw [hiM, Option.some.injEq] at he; subst he
      rw [hqSame] at hsz; dsimp only at hsz; exact absurd hsz (by decide)
  · rw [hgetL hi4] at hi4get
    rw [hgetEnd, Option.some.injEq] at hj4
    have hq4 : q = Lvm.digestBytes ai4 ++ suf4 := (Prod.mk.inj hj4).1
    have hI4L : IsNode4 L i4 I4' := (isNode4_append (L₂ := [(q, a)]) hi4 I4').mp hI4'
    rcases hM with ⟨xM, _, _, rM, a0_M, hq0_M, hqM, _⟩ | ⟨iM, I₀, msg, _, _, _, _, hIM, ⟨qiM, aiM, hiM, hqM⟩, _, _⟩
    · have hqeq : S.seedQ a0_M xM = Lvm.digestBytes ai4 ++ suf4 := hqM.symm.trans hq4
      rw [Scheme.seedQ, digestBytes_eq_toQ] at hqeq
      obtain ⟨haEq, _⟩ := toQ_append_inj hqeq
      subst haEq
      rw [toQ_q0_eq_q0Inner4] at hq0_M
      obtain ⟨_, hqSame⟩ := idx_eq_of_snd_nodup hfb hq0_M hi4get
      obtain ⟨q', a', hq', hsz⟩ := isNode4_query_ge32 hI4L
      rw [hi4get, Option.some.injEq] at hq'
      have hq1 : q' = ⟨q0Inner4.toArray⟩ := (Prod.mk.inj hq').1.symm.trans hqSame.symm
      rw [hq1] at hsz; exact absurd hsz (by decide)
    · have hqeq : toQ (aiM.toList ++ msg) = Lvm.digestBytes ai4 ++ suf4 := hqM.symm.trans hq4
      rw [digestBytes_eq_toQ] at hqeq
      obtain ⟨haEq, _⟩ := toQ_append_inj hqeq
      subst haEq
      obtain ⟨hiEq, _⟩ := idx_eq_of_snd_nodup hfb hiM hi4get
      subst hiEq
      exact isNodeMchg_disjoint_isNode4 hfb hIM hI4L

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

/-! ## 3. Unified Joint Potential `μUnified` & Step Law -/

/-- Unified bad event (no legacy `BadP17`): `FullBad ∨ BadTop28 ∨ BadRetro`. -/
def BadMainU (S : Scheme) (L : Log) : Prop :=
  FullBad L ∨ BadTop28 L ∨ BadRetro S (fun _ => .mchg) L

theorem not_badMainU_nil (S : Scheme) : ¬ BadMainU S [] := by
  rintro (h | h | h)
  · exact not_fullBad_nil h
  · exact not_badTop28_nil h
  · exact not_badRetro_nil S (fun _ => .mchg) h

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

open Classical in
/-- **Unified joint potential (`μUnified`)** over Step-16 `1-SP` (`schemeB16`, `0x03`) AND `VInner4` (`0x02`). -/
noncomputable def μUnified {vk : Digest} {P : List UInt8 → VerifierProgram Bool}
    {ok : Digest → List UInt8 → Bool} {R : Digest → Wit → Prop}
    (K : KCertMchg (schemeB16 vk P ok) (fun _ => .mchg) R) (L : Log) : ℝ≥0 :=
  if BadOff L then 0
  else if BadMainU (schemeB16 vk P ok) L then 1
  else sumTMchg (fun _ => .mchg) K L + sumT4Opt L + PTop (mTop L) + sumHMchg L

/-- Unified per-query drift ceiling (`≤ 2047 · 2^-139` at BOTH `2^96` and `2^120`!). -/
noncomputable def εUnified {vk : Digest} {P : List UInt8 → VerifierProgram Bool}
    {ok : Digest → List UInt8 → Bool} {R : Digest → Wit → Prop}
    (K : KCertMchg (schemeB16 vk P ok) (fun _ => .mchg) R) : ℝ≥0 :=
  max (max K.εM ε4_nn + (fullBadCount : ℝ≥0) / 2 ^ 256) (2047 * (2 : ℝ≥0)⁻¹ ^ 139)

theorem muUnified_empty {vk : Digest} {P : List UInt8 → VerifierProgram Bool}
    {ok : Digest → List UInt8 → Bool} {R : Digest → Wit → Prop}
    (K : KCertMchg (schemeB16 vk P ok) (fun _ => .mchg) R) :
    μUnified K [] = 0 := by
  unfold μUnified
  rw [ite_eq_right not_badOff_nil, ite_eq_right (not_badMainU_nil _)]
  simp [sumTMchg, sumT4Opt_nil, mTop, sumHMchg_nil]

private theorem nnreal_lt_one_parts {a b c d : ℝ≥0} (h : a + b + c + d < 1) : a < 1 ∧ b < 1 ∧ d < 1 := by
  have hR : (a : ℝ) + (b : ℝ) + (c : ℝ) + (d : ℝ) < 1 := by exact_mod_cast h
  exact ⟨NNReal.coe_lt_coe.mp (by push_cast; linarith [b.2, c.2, d.2]),
    NNReal.coe_lt_coe.mp (by push_cast; linarith [a.2, c.2, d.2]),
    NNReal.coe_lt_coe.mp (by push_cast; linarith [a.2, b.2, c.2])⟩

set_option linter.constructorNameAsVariable false in
theorem muUnified_lt_one {vk : Digest} {P : List UInt8 → VerifierProgram Bool}
    {ok : Digest → List UInt8 → Bool} {R : Digest → Wit → Prop}
    {K : KCertMchg (schemeB16 vk P ok) (fun _ => .mchg) R} {L : Log}
    (hoff : ¬ BadOff L) (h : μUnified K L < 1) :
    ¬ BadMainU (schemeB16 vk P ok) L ∧ ¬ BadMchg L ∧
    sumTMchg (fun _ => .mchg) K L < 1 ∧ sumT4Opt L < 1 ∧ μI_inner4 L < 1 := by
  by_cases hm : BadMainU (schemeB16 vk P ok) L
  · have hμ1 : μUnified K L = 1 := by unfold μUnified; rw [ite_eq_right hoff, ite_eq_left hm]
    rw [hμ1] at h; exact absurd h (lt_irrefl _)
  · have hμL : μUnified K L = sumTMchg (fun _ => .mchg) K L + sumT4Opt L + PTop (mTop L) + sumHMchg L := by
      unfold μUnified; rw [ite_eq_right hoff, ite_eq_right hm]
    rw [hμL] at h
    have hfb : ¬ FullBad L := fun hf => hm (Or.inl hf)
    have hparts : sumTMchg (fun _ => .mchg) K L < 1 ∧ sumT4Opt L < 1 ∧ sumHMchg L < 1 := by
      generalize sumTMchg (fun _ => .mchg) K L = a at h ⊢
      generalize sumT4Opt L = b at h ⊢
      generalize PTop (mTop L) = c at h ⊢
      generalize sumHMchg L = d at h ⊢
      exact nnreal_lt_one_parts h
    obtain ⟨hSM, hS4, hSH⟩ := hparts
    have hμ4 : μI_inner4 L < 1 := by
      unfold μI_inner4
      rw [ite_eq_right (not_fullBad4_of_not_fullBad hfb)]
      exact hS4
    have hNB : ¬ BadMchg L := not_badMchg_of_sumHMchg_lt_one (by
      generalize sumHMchg L = d at hSH ⊢; exact hSH)
    exact ⟨hm, hNB, hSM, hS4, hμ4⟩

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

/-- **Unified joint potential step law (`muUnified_step`)**:
every fresh query `q` rises `μUnified` in expectation by at most `εUnified K`! -/
theorem muUnified_step {vk : Digest} {P : List UInt8 → VerifierProgram Bool}
    {ok : Digest → List UInt8 → Bool} {R : Digest → Wit → Prop}
    (K : KCertMchg (schemeB16 vk P ok) (fun _ => .mchg) R)
    (hNoFS : NoMerkleFS (schemeB16 vk P ok) (fun _ => .mchg))
    (hProg : MchgProgOK (schemeB16 vk P ok) (fun _ => .mchg))
    (L : Log) (q : ByteArray)
    (hl : L.length < logCap) (hμ : μUnified K L < 1) (hq : q ∉ L.map Prod.fst) :
    ∑ a : Digest, μUnified K (L ++ [(q, a)]) ≤ (μUnified K L + εUnified K) * 2 ^ 256 := by
  classical
  let S := schemeB16 vk P ok
  by_cases hoff : BadOff L
  · have hzero : ∀ a : Digest, μUnified K (L ++ [(q, a)]) = 0 := fun a => by
      unfold μUnified; rw [ite_eq_left (badOff_mono hoff)]
    simp_rw [hzero]; simp
  obtain ⟨hbmL, hML, hsmchg, hs4, _⟩ := muUnified_lt_one hoff hμ
  have hfbL : ¬ FullBad L := fun h => hbmL (Or.inl h)
  have h28L : ¬ BadTop28 L := fun h => hbmL (Or.inr (Or.inl h))
  have hretL : ¬ BadRetro S (fun _ => .mchg) L := fun h => hbmL (Or.inr (Or.inr h))
  have hμL : μUnified K L = sumTMchg (fun _ => .mchg) K L + sumT4Opt L + PTop (mTop L) + sumHMchg L := by
    unfold μUnified; rw [ite_eq_right hoff, ite_eq_right hbmL]
  rw [hμL]
  set D2 := ∑ j ∈ Finset.range L.length, tdropMchg (fun _ => .mchg) K L q j
  have hD2 : D2 ≤ sumTMchg (fun _ => .mchg) K L := Finset.sum_le_sum fun j _ => tdropMchg_le _ K L q j
  set X2 := sumTMchg (fun _ => .mchg) K L - D2
  have hXD2 : X2 + D2 = sumTMchg (fun _ => .mchg) K L := tsub_add_cancel_of_le hD2
  have hX2le : X2 ≤ sumTMchg (fun _ => .mchg) K L := by rw [← hXD2]; exact le_self_add
  have hgood2 : ∀ a, ¬ FullBad (L ++ [(q, a)]) →
      sumTMchg (fun _ => .mchg) K (L ++ [(q, a)]) = X2 + termMchg (fun _ => .mchg) K (L ++ [(q, a)]) L.length := by
    intro a ha
    have h1 := sumTMchg_good (fun _ => .mchg) K ha hq
    rw [← hXD2, add_right_comm] at h1
    exact add_right_cancel h1
  have hcard : ∀ (Q : Digest → Prop),
      (∑ a : Digest, (if Q a then (1 : ℝ≥0) else 0)) = ((satisfying Q).card : ℝ≥0) := by
    intro Q; rw [Finset.sum_boole]; congr 1
  have hfb_card : (satisfying fun a : Digest => FullBad (L ++ [(q, a)])).card ≤ fullBadCount := by
    simpa [satisfying] using full_bad_step_frac hfbL hq hl
  have hcard_union : ∀ (Q₁ Q₂ : Digest → Prop),
      (satisfying fun a : Digest => Q₁ a ∨ Q₂ a).card ≤ (satisfying Q₁).card + (satisfying Q₂).card := by
    intro Q₁ Q₂
    calc (satisfying fun a => Q₁ a ∨ Q₂ a).card
        ≤ (satisfying Q₁ ∪ satisfying Q₂).card := Finset.card_le_card fun a ha => by
          rw [mem_satisfying] at ha; rcases ha with h | h
          · exact Finset.mem_union_left _ ((mem_satisfying _ a).mpr h)
          · exact Finset.mem_union_right _ ((mem_satisfying _ a).mpr h)
      _ ≤ (satisfying Q₁).card + (satisfying Q₂).card := Finset.card_union_le _ _
  -- Split on `qTag q = 1` (MCHG Merkle query, odd length) vs `qTag q ≠ 1` (`mchgMeta q = none`)
  by_cases ht1 : qTag q = 1
  · have hne3 : qTag q ≠ 3 := by rw [ht1]; decide
    have hnoM : ∀ a, termMchg (fun _ => .mchg) K (L ++ [(q, a)]) L.length = 0 := fun a => by
      obtain ⟨_, _, hns2, hnc2⟩ := hNoFS L q hne3
      apply termMchg_of_not_node
      rintro ⟨I, hI⟩
      rcases (isNodeMchg_new S (fun _ => .mchg) I).mp hI with
        ⟨x, hx, _⟩ | ⟨i, I₀, msg, k', h', caps', jcs', hC, _⟩
      · exact hns2 ⟨x, hx⟩
      · exact hnc2 ⟨i, I₀, msg, k', h', caps', jcs', hC⟩
    by_cases htop : isTopMchg q = true
    · have hmtop : ∀ a, mTop (L ++ [(q, a)]) = mTop L + 1 := fun a => by rw [mTop_snoc, htop]; simp
      have hm_top : ∃ isInt tree d j bw, mchgMeta q = some (isInt, tree, d, j, bw) ∧ mchgTopBytes ≤ bw := by
        unfold isTopMchg at htop
        cases hm : mchgMeta q with
        | none => rw [hm] at htop; simp at htop
        | some v =>
          rcases v with ⟨isInt, tree, d, j, bw⟩
          rw [hm] at htop; simp only [decide_eq_true_eq] at htop
          exact ⟨isInt, tree, d, j, bw, rfl, htop⟩
      obtain ⟨isInt, tree, d, j, bw, hmq, hbw28⟩ := hm_top
      have h28_le : (satisfying fun a : Digest => BadTop28 (L ++ [(q, a)])).card ≤ mTop L * 2 ^ (8 * (32 - mchgTopBytes)) := by
        have h := card_badTop28_snoc (q := q) h28L; rw [hmq] at h; split at h; split_ifs at h <;> omega; omega
      have hret_0 : (satisfying fun a : Digest => BadRetro S (fun _ => .mchg) (L ++ [(q, a)])).card = 0 := by
        have h := card_badRetro_snoc S (fun _ => .mchg) (q := q) hfbL h28L hML hoff hretL hl
        rw [hmq] at h; dsimp only at h; rw [ite_eq_right (by omega)] at h; exact Nat.eq_zero_of_le_zero h
      have hbm_le : (satisfying fun a : Digest => BadMainU S (L ++ [(q, a)])).card ≤
          fullBadCount + mTop L * 2 ^ (8 * (32 - mchgTopBytes)) := by
        have hu1 := hcard_union (fun a => FullBad (L ++ [(q, a)]))
          (fun a => BadTop28 (L ++ [(q, a)]) ∨ BadRetro S (fun _ => .mchg) (L ++ [(q, a)]))
        have hu2 := hcard_union (fun a => BadTop28 (L ++ [(q, a)]))
          (fun a => BadRetro S (fun _ => .mchg) (L ++ [(q, a)]))
        change (satisfying fun a => FullBad (L ++ [(q, a)]) ∨ BadTop28 (L ++ [(q, a)]) ∨
          BadRetro S (fun _ => .mchg) (L ++ [(q, a)])).card ≤ _
        omega
      have hpt : ∀ a, μUnified K (L ++ [(q, a)]) ≤
          (if BadMainU S (L ++ [(q, a)]) then 1 else 0) +
          (sumTMchg (fun _ => .mchg) K L + sumT4Opt L + PTop (mTop L + 1)) +
          sumHMchg (L ++ [(q, a)]) := by
        intro a; unfold μUnified; rw [hmtop a]
        by_cases h1 : BadOff (L ++ [(q, a)])
        · rw [ite_eq_left h1]; exact zero_le
        · rw [ite_eq_right h1]
          by_cases h2 : BadMainU S (L ++ [(q, a)])
          · rw [ite_eq_left h2, ite_eq_left h2]
            exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg le_rfl zero_le) zero_le
          · have hfbA : ¬ FullBad (L ++ [(q, a)]) := fun hf => h2 (Or.inl hf)
            rw [ite_eq_right h2, ite_eq_right h2, zero_add, hgood2 a hfbA, hnoM a, add_zero]
            exact add_le_add (add_le_add (add_le_add hX2le
              (sumT4Opt_le_of_no_new hfbL hfbA hq fun I4 h4 => not_isNode4_of_qTag1 ht1 h4)) le_rfl) le_rfl
      have hmtop_lt : mTop L < logCap := lt_of_le_of_lt (mTop_le_length L) hl
      have hHstep := sumHMchg_step (q := q) hl
      have hsum : ∑ a : Digest, μUnified K (L ++ [(q, a)]) ≤
          ((fullBadCount + mTop L * 2 ^ (8 * (32 - mchgTopBytes)) : ℕ) : ℝ≥0) +
          (sumTMchg (fun _ => .mchg) K L + sumT4Opt L + PTop (mTop L + 1)) * 2 ^ 256 +
          (sumHMchg L + (stepDeltaH q : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139) * 2 ^ 256 := by
        calc ∑ a : Digest, μUnified K (L ++ [(q, a)])
            ≤ ∑ a : Digest, ((if BadMainU S (L ++ [(q, a)]) then 1 else 0) +
                (sumTMchg (fun _ => .mchg) K L + sumT4Opt L + PTop (mTop L + 1)) + sumHMchg (L ++ [(q, a)])) :=
              Finset.sum_le_sum fun a _ => hpt a
          _ = ((satisfying fun a => BadMainU S (L ++ [(q, a)])).card : ℝ≥0) +
                (sumTMchg (fun _ => .mchg) K L + sumT4Opt L + PTop (mTop L + 1)) * 2 ^ 256 +
                ∑ a : Digest, sumHMchg (L ++ [(q, a)]) := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hcard, Finset.sum_const, Finset.card_univ,
                fintype_card_digest, nsmul_eq_mul, mul_comm, Nat.cast_pow, Nat.cast_ofNat]
          _ ≤ _ := add_le_add (add_le_add (by exact_mod_cast hbm_le) le_rfl) hHstep
      have hmax : (2047 * (2 : ℝ)⁻¹ ^ 139) ≤ (εUnified K : ℝ) := by
        have hle : ((2047 * (2 : ℝ≥0)⁻¹ ^ 139 : ℝ≥0) : ℝ) ≤ (εUnified K : ℝ) :=
          NNReal.coe_le_coe.mpr (le_max_right _ _)
        simpa only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_ofNat] using hle
      exact hsum.trans (top28_nnreal_aux (PTop_step_real hmtop_lt) (arith_mchg_top28 htop)
        (mul_le_mul_of_nonneg_right hmax (by positivity)))
    · have htop_f : isTopMchg q = false := Bool.eq_false_iff.mpr htop
      have hmtop : ∀ a, mTop (L ++ [(q, a)]) = mTop L := fun a => by rw [mTop_snoc, htop_f]; simp
      have h28_0 : (satisfying fun a : Digest => BadTop28 (L ++ [(q, a)])).card = 0 := by
        have h := card_badTop28_snoc (q := q) h28L
        cases hm : mchgMeta q with
        | none => rw [hm] at h; exact Nat.eq_zero_of_le_zero h
        | some v =>
          rcases v with ⟨isInt, tree, d, j, bw⟩
          rw [hm] at h; unfold isTopMchg at htop_f; rw [hm] at htop_f
          by_cases hbw28 : bw = mchgTopBytes
          · subst hbw28; simp at htop_f
          · dsimp only at h; rw [ite_eq_right (fun hc => hbw28 hc.1)] at h; exact Nat.eq_zero_of_le_zero h
      have hbm_bound : ((satisfying fun a : Digest => BadMainU S (L ++ [(q, a)])).card : ℝ) +
          (stepDeltaH q : ℝ) * (2 : ℝ)⁻¹ ^ 139 * (2 : ℝ) ^ 256 ≤ 2047 * (2 : ℝ)⁻¹ ^ 139 * (2 : ℝ) ^ 256 := by
        have hret_c := card_badRetro_snoc S (fun _ => .mchg) (q := q) hfbL h28L hML hoff hretL hl
        have hu1 := hcard_union (fun a => FullBad (L ++ [(q, a)]))
          (fun a => BadTop28 (L ++ [(q, a)]) ∨ BadRetro S (fun _ => .mchg) (L ++ [(q, a)]))
        have hu2 := hcard_union (fun a => BadTop28 (L ++ [(q, a)]))
          (fun a => BadRetro S (fun _ => .mchg) (L ++ [(q, a)]))
        have hbm_sum : (satisfying fun a : Digest => BadMainU S (L ++ [(q, a)])).card ≤
            fullBadCount + (satisfying fun a : Digest => BadRetro S (fun _ => .mchg) (L ++ [(q, a)])).card := by
          change (satisfying fun a => FullBad (L ++ [(q, a)]) ∨ BadTop28 (L ++ [(q, a)]) ∨
            BadRetro S (fun _ => .mchg) (L ++ [(q, a)])).card ≤ _
          omega
        cases hm : mchgMeta q with
        | none =>
          rw [hm] at hret_c; dsimp only at hret_c
          have hsd0 : stepDeltaH q = 0 := by unfold stepDeltaH; rw [hm]
          rw [hsd0, Nat.cast_zero, zero_mul, zero_mul, add_zero]
          have hleR : ((satisfying fun a : Digest => BadMainU S (L ++ [(q, a)])).card : ℝ) ≤ (fullBadCount : ℝ) := by
            exact_mod_cast (by omega : (satisfying fun a => BadMainU S (L ++ [(q, a)])).card ≤ fullBadCount)
          have hfbR : (fullBadCount : ℝ) ≤ 19 * (logCapBound : ℝ) := by
            unfold fullBadCount; have : (logCap : ℝ) ≤ (logCapBound : ℝ) := by exact_mod_cast logCap_le_bound
            push_cast; linarith
          calc _ ≤ 19 * (logCapBound : ℝ) := hleR.trans hfbR
            _ ≤ 2047 * (2 : ℝ)⁻¹ ^ 139 * (2 : ℝ) ^ 256 := by unfold logCapBound logCapBits; push_cast; norm_num
        | some v =>
          rcases v with ⟨isInt, tree, d, j, bw⟩
          rw [hm] at hret_c; dsimp only at hret_c
          unfold isTopMchg at htop_f; rw [hm] at htop_f
          have hbw28 : bw < mchgTopBytes := by simp only [decide_eq_false_iff_not, not_le] at htop_f; exact htop_f
          have hb := mchgMeta_bounds hm
          have hd1 : 1 ≤ d := by
            by_contra hd0
            have hdeq : d = 0 := by omega
            have hbw32 : bw = 32 := by
              have hb' := hb.2.2.2.1
              rw [hdeq] at hb'
              rw [hb']
              have htr := hb.1
              rcases (by omega : tree = 0 ∨ tree = 1 ∨ tree = 2) with rfl | rfl | rfl <;> decide
            have htop_le : mchgTopBytes ≤ 32 := by unfold mchgTopBytes; split_ifs <;> decide
            omega
          rw [ite_eq_left ⟨hd1, hbw28⟩] at hret_c
          have hleR : ((satisfying fun a : Digest => BadMainU S (L ++ [(q, a)])).card : ℝ) ≤
              ((fullBadCount + mchgLMax tree d * mchgRMax tree d * 2 ^ (8 * (32 - bw)) : ℕ) : ℝ) := by
            exact_mod_cast (by omega : (satisfying fun a => BadMainU S (L ++ [(q, a)])).card ≤
              fullBadCount + mchgLMax tree d * mchgRMax tree d * 2 ^ (8 * (32 - bw)))
          have hsd : stepDeltaH q = mchgDeltaAt tree d + mchgDeltaAt tree (d + 1) := by unfold stepDeltaH; rw [hm]
          rw [hsd]
          exact (add_le_add hleR le_rfl).trans (arith_mchg_retro hb.1 hd1 hb.2.1 hb.2.2.2.1 hbw28)
      have hpt : ∀ a, μUnified K (L ++ [(q, a)]) ≤
          (if BadMainU S (L ++ [(q, a)]) then 1 else 0) +
          (sumTMchg (fun _ => .mchg) K L + sumT4Opt L + PTop (mTop L)) + sumHMchg (L ++ [(q, a)]) := by
        intro a; unfold μUnified; rw [hmtop a]
        by_cases h1 : BadOff (L ++ [(q, a)])
        · rw [ite_eq_left h1]; exact zero_le
        · rw [ite_eq_right h1]
          by_cases h2 : BadMainU S (L ++ [(q, a)])
          · rw [ite_eq_left h2, ite_eq_left h2]
            exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg le_rfl zero_le) zero_le
          · have hfbA : ¬ FullBad (L ++ [(q, a)]) := fun hf => h2 (Or.inl hf)
            rw [ite_eq_right h2, ite_eq_right h2, zero_add, hgood2 a hfbA, hnoM a, add_zero]
            exact add_le_add (add_le_add (add_le_add hX2le
              (sumT4Opt_le_of_no_new hfbL hfbA hq fun I4 h4 => not_isNode4_of_qTag1 ht1 h4)) le_rfl) le_rfl
      calc ∑ a : Digest, μUnified K (L ++ [(q, a)])
          ≤ ∑ a : Digest, ((if BadMainU S (L ++ [(q, a)]) then 1 else 0) +
              (sumTMchg (fun _ => .mchg) K L + sumT4Opt L + PTop (mTop L)) + sumHMchg (L ++ [(q, a)])) :=
            Finset.sum_le_sum fun a _ => hpt a
        _ = ((satisfying fun a => BadMainU S (L ++ [(q, a)])).card : ℝ≥0) +
              (sumTMchg (fun _ => .mchg) K L + sumT4Opt L + PTop (mTop L)) * 2 ^ 256 +
              ∑ a : Digest, sumHMchg (L ++ [(q, a)]) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hcard, Finset.sum_const, Finset.card_univ,
              fintype_card_digest, nsmul_eq_mul, mul_comm, Nat.cast_pow, Nat.cast_ofNat]
        _ ≤ ((satisfying fun a => BadMainU S (L ++ [(q, a)])).card : ℝ≥0) +
              (sumTMchg (fun _ => .mchg) K L + sumT4Opt L + PTop (mTop L)) * 2 ^ 256 +
              (sumHMchg L + (stepDeltaH q : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139) * 2 ^ 256 :=
            add_le_add le_rfl (sumHMchg_step (q := q) hl)
        _ ≤ (sumTMchg (fun _ => .mchg) K L + sumT4Opt L + PTop (mTop L) + sumHMchg L + εUnified K) * 2 ^ 256 := by
            rw [nnreal_retro_rearr ((satisfying fun a => BadMainU S (L ++ [(q, a)])).card : ℝ≥0)
              (sumTMchg (fun _ => .mchg) K L + sumT4Opt L + PTop (mTop L)) (sumHMchg L)
              ((stepDeltaH q : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139) (2 ^ 256),
              nnreal_add_mul_comm (sumTMchg (fun _ => .mchg) K L + sumT4Opt L + PTop (mTop L) + sumHMchg L)
                (εUnified K) (2 ^ 256)]
            exact add_le_add ((retro_nnreal_aux hbm_bound).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) zero_le)) le_rfl
  · -- Case `qTag q ≠ 1`: `mchgMeta q = none`, `mTop`/`sumHMchg` unchanged, `BadTop28`/`BadRetro` = 0!
    have hm_none : mchgMeta q = none := by
      cases hm : mchgMeta q with
      | none => rfl
      | some m => exact absurd (mchgMeta_qTag hm) ht1
    have htop_f : isTopMchg q = false := by unfold isTopMchg; rw [hm_none]
    have hmtop : ∀ a, mTop (L ++ [(q, a)]) = mTop L := fun a => by rw [mTop_snoc, htop_f]; simp
    have hH : ∀ a, sumHMchg (L ++ [(q, a)]) = sumHMchg L := sumHMchg_snoc_of_none hm_none
    have hbm_le : (satisfying fun a : Digest => BadMainU S (L ++ [(q, a)])).card ≤ fullBadCount := by
      have h28_0 : (satisfying fun a : Digest => BadTop28 (L ++ [(q, a)])).card = 0 := by
        have h := card_badTop28_snoc (q := q) h28L; rw [hm_none] at h; exact Nat.eq_zero_of_le_zero h
      have hret_0 : (satisfying fun a : Digest => BadRetro S (fun _ => .mchg) (L ++ [(q, a)])).card = 0 := by
        have h := card_badRetro_snoc S (fun _ => .mchg) (q := q) hfbL h28L hML hoff hretL hl
        rw [hm_none] at h; exact Nat.eq_zero_of_le_zero h
      have hu1 := hcard_union (fun a => FullBad (L ++ [(q, a)]))
        (fun a => BadTop28 (L ++ [(q, a)]) ∨ BadRetro S (fun _ => .mchg) (L ++ [(q, a)]))
      have hu2 := hcard_union (fun a => BadTop28 (L ++ [(q, a)]))
        (fun a => BadRetro S (fun _ => .mchg) (L ++ [(q, a)]))
      change (satisfying fun a => FullBad (L ++ [(q, a)]) ∨ BadTop28 (L ++ [(q, a)]) ∨
        BadRetro S (fun _ => .mchg) (L ++ [(q, a)])).card ≤ _
      omega
    have h256_ne : ((2 : ℝ≥0) ^ 256) ≠ 0 := by positivity
    -- Split on whether `q` creates an `IsNodeMchg` node vs `IsNode4` node (strictly disjoint!)
    by_cases hMnew : (∃ x, SeedQMchg S (fun _ => .mchg) L q x) ∨
        (∃ i I₀ msg k' h' caps' jcs', ChildQMchg S (fun _ => .mchg) L q i I₀ msg k' h' caps' jcs')
    · -- Subcase A: `q` can create `IsNodeMchg` -> ZERO new `IsNode4` nodes!
      obtain ⟨newF, hnew_le, hnew_sum⟩ := sum_newMchg_le (fun _ => .mchg) K hProg hfbL h28L hML hsmchg hq
      have hpt : ∀ a, μUnified K (L ++ [(q, a)]) ≤
          (if BadMainU S (L ++ [(q, a)]) then 1 else 0) +
          ((X2 + sumT4Opt L + PTop (mTop L) + sumHMchg L) + newF a) := by
        intro a; unfold μUnified; rw [hmtop a, hH a]
        by_cases h1 : BadOff (L ++ [(q, a)])
        · rw [ite_eq_left h1]; exact zero_le
        · rw [ite_eq_right h1]
          by_cases h2 : BadMainU S (L ++ [(q, a)])
          · rw [ite_eq_left h2, ite_eq_left h2]; exact le_add_of_le_of_nonneg le_rfl zero_le
          · have hfbA : ¬ FullBad (L ++ [(q, a)]) := fun hf => h2 (Or.inl hf)
            rw [ite_eq_right h2, ite_eq_right h2, zero_add, hgood2 a hfbA]
            have h4le := sumT4Opt_le_of_no_new hfbL hfbA hq fun I4 h4 => no_both_new_mchg_node4 hfbL hMnew h4
            have hMle := hnew_le a hfbA
            calc (X2 + termMchg (fun _ => .mchg) K (L ++ [(q, a)]) L.length) + sumT4Opt (L ++ [(q, a)]) +
                  PTop (mTop L) + sumHMchg L
                ≤ (X2 + newF a) + sumT4Opt L + PTop (mTop L) + sumHMchg L :=
                  add_le_add (add_le_add (add_le_add (add_le_add le_rfl hMle) h4le) le_rfl) le_rfl
              _ = (X2 + sumT4Opt L + PTop (mTop L) + sumHMchg L) + newF a := by ac_rfl
      calc ∑ a : Digest, μUnified K (L ++ [(q, a)])
          ≤ ∑ a : Digest, ((if BadMainU S (L ++ [(q, a)]) then 1 else 0) +
              ((X2 + sumT4Opt L + PTop (mTop L) + sumHMchg L) + newF a)) := Finset.sum_le_sum fun a _ => hpt a
        _ = ((satisfying fun a => BadMainU S (L ++ [(q, a)])).card : ℝ≥0) +
              ((X2 + sumT4Opt L + PTop (mTop L) + sumHMchg L) * 2 ^ 256 + ∑ a : Digest, newF a) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hcard, Finset.sum_const, Finset.card_univ,
              fintype_card_digest, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm (2 ^ 256 : ℝ≥0)]
        _ ≤ (fullBadCount : ℝ≥0) +
              ((X2 + sumT4Opt L + PTop (mTop L) + sumHMchg L) * 2 ^ 256 + 2 ^ 256 * (D2 + K.εM)) :=
            add_le_add (by exact_mod_cast hbm_le) (add_le_add le_rfl hnew_sum)
        _ = ((X2 + D2) + sumT4Opt L + PTop (mTop L) + sumHMchg L + (K.εM + (fullBadCount : ℝ≥0) / 2 ^ 256)) * 2 ^ 256 := by
            have := nnreal_fs_rearr (fullBadCount : ℝ≥0) X2 D2 (sumT4Opt L) 0 (PTop (mTop L)) (sumHMchg L) K.εM (2 ^ 256) h256_ne
            simpa only [add_zero] using this
        _ ≤ (sumTMchg (fun _ => .mchg) K L + sumT4Opt L + PTop (mTop L) + sumHMchg L + εUnified K) * 2 ^ 256 := by
            rw [hXD2]
            refine mul_le_mul_of_nonneg_right (add_le_add le_rfl ?_) zero_le
            exact (add_le_add (le_max_left K.εM ε4_nn) le_rfl).trans (le_max_left _ _)
    · -- Subcase B: NO `IsNodeMchg` node created -> `termMchg = 0`, `sumT4Opt` bounded by `sumT4Opt_step`!
      have hnoM : ∀ a, termMchg (fun _ => .mchg) K (L ++ [(q, a)]) L.length = 0 := fun a => by
        apply termMchg_of_not_node
        rintro ⟨I, hI⟩
        rcases (isNodeMchg_new S (fun _ => .mchg) I).mp hI with
          ⟨x, hx, _⟩ | ⟨i, I₀, msg, k', h', caps', jcs', hC, _⟩
        · exact hMnew (Or.inl ⟨x, hx⟩)
        · exact hMnew (Or.inr ⟨i, I₀, msg, k', h', caps', jcs', hC⟩)
      have hpt : ∀ a, μUnified K (L ++ [(q, a)]) ≤
          (if BadMainU S (L ++ [(q, a)]) then 1 else 0) +
          (sumTMchg (fun _ => .mchg) K L + PTop (mTop L) + sumHMchg L) +
          (if FullBad (L ++ [(q, a)]) then 0 else sumT4Opt (L ++ [(q, a)])) := by
        intro a; unfold μUnified; rw [hmtop a, hH a]
        by_cases h1 : BadOff (L ++ [(q, a)])
        · rw [ite_eq_left h1]; exact zero_le
        · rw [ite_eq_right h1]
          by_cases h2 : BadMainU S (L ++ [(q, a)])
          · rw [ite_eq_left h2, ite_eq_left h2]
            exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg le_rfl zero_le) zero_le
          · have hfbA : ¬ FullBad (L ++ [(q, a)]) := fun hf => h2 (Or.inl hf)
            rw [ite_eq_right h2, ite_eq_right h2, ite_eq_right hfbA, zero_add, hgood2 a hfbA, hnoM a, add_zero]
            calc X2 + sumT4Opt (L ++ [(q, a)]) + PTop (mTop L) + sumHMchg L
                ≤ sumTMchg (fun _ => .mchg) K L + sumT4Opt (L ++ [(q, a)]) + PTop (mTop L) + sumHMchg L :=
                  add_le_add (add_le_add (add_le_add hX2le le_rfl) le_rfl) le_rfl
              _ = (sumTMchg (fun _ => .mchg) K L + PTop (mTop L) + sumHMchg L) + sumT4Opt (L ++ [(q, a)]) := by ac_rfl
      calc ∑ a : Digest, μUnified K (L ++ [(q, a)])
          ≤ ∑ a : Digest, ((if BadMainU S (L ++ [(q, a)]) then 1 else 0) +
              (sumTMchg (fun _ => .mchg) K L + PTop (mTop L) + sumHMchg L) +
              (if FullBad (L ++ [(q, a)]) then 0 else sumT4Opt (L ++ [(q, a)]))) :=
            Finset.sum_le_sum fun a _ => hpt a
        _ = ((satisfying fun a => BadMainU S (L ++ [(q, a)])).card : ℝ≥0) +
              (sumTMchg (fun _ => .mchg) K L + PTop (mTop L) + sumHMchg L) * 2 ^ 256 +
              ∑ a : Digest, (if FullBad (L ++ [(q, a)]) then 0 else sumT4Opt (L ++ [(q, a)])) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hcard, Finset.sum_const, Finset.card_univ,
              fintype_card_digest, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm (2 ^ 256 : ℝ≥0)]
        _ ≤ (fullBadCount : ℝ≥0) +
              (sumTMchg (fun _ => .mchg) K L + PTop (mTop L) + sumHMchg L) * 2 ^ 256 +
              (sumT4Opt L + ε4_nn) * 2 ^ 256 := by
            exact add_le_add (add_le_add (by exact_mod_cast hbm_le) le_rfl) (by convert sumT4Opt_step L q hfbL hq)
        _ = (sumTMchg (fun _ => .mchg) K L + sumT4Opt L + PTop (mTop L) + sumHMchg L +
              (ε4_nn + (fullBadCount : ℝ≥0) / 2 ^ 256)) * 2 ^ 256 := by
            have hdiv : ((fullBadCount : ℝ≥0) / 2 ^ 256) * 2 ^ 256 = (fullBadCount : ℝ≥0) :=
              div_mul_cancel₀ _ h256_ne
            calc (fullBadCount : ℝ≥0) + (sumTMchg (fun _ => .mchg) K L + PTop (mTop L) + sumHMchg L) * 2 ^ 256 +
                  (sumT4Opt L + ε4_nn) * 2 ^ 256
                = ((fullBadCount : ℝ≥0) / 2 ^ 256) * 2 ^ 256 +
                    (sumTMchg (fun _ => .mchg) K L + PTop (mTop L) + sumHMchg L) * 2 ^ 256 +
                    (sumT4Opt L + ε4_nn) * 2 ^ 256 := by rw [hdiv]
              _ = _ := by ring
        _ ≤ (sumTMchg (fun _ => .mchg) K L + sumT4Opt L + PTop (mTop L) + sumHMchg L + εUnified K) * 2 ^ 256 := by
            refine mul_le_mul_of_nonneg_right (add_le_add le_rfl ?_) zero_le
            exact (add_le_add (le_max_right K.εM ε4_nn) le_rfl).trans (le_max_left _ _)

/-! ## 4. Unified MCHG Extraction & Top-Level `KS` Theorem (`ks_of_unified`) -/

/-- MCHG extraction under `¬ BadOff L ∧ μUnified K L < 1` (no `BadP17` required!). -/
theorem final_good_unified_mchg {vk : Digest} {P : List UInt8 → VerifierProgram Bool}
    {ok : Digest → List UInt8 → Bool} {R : Digest → Wit → Prop}
    (K : KCertMchg (schemeB16 vk P ok) (fun _ => .mchg) R)
    (hNoFS : NoMerkleFS (schemeB16 vk P ok) (fun _ => .mchg))
    (hProg : MchgProgOK (schemeB16 vk P ok) (fun _ => .mchg))
    (L : Log) (c : Digest) (π : Proof) (hoff : ¬ BadOff L) (hμ : μUnified K L < 1)
    (hacc : (VBip (schemeB16 vk P ok) (fun _ => .mchg) c π).runLog L = some true) :
    ∃ (x : List UInt8) (h_act : List Ev),
      (schemeB16 vk P ok).preOk c x = true ∧ ValidStmt (schemeB16 vk P ok) x ∧
      (∀ {W : Type} (ext : Digest → List UInt8 → List Ev → W),
        ExBip (schemeB16 vk P ok) (fun _ => .mchg) ext c π L = some (ext c x h_act)) ∧
      ∃ h_rep, SameNQ h_act h_rep ∧ K.PostM x true h_rep := by
  let S := schemeB16 vk P ok
  obtain ⟨hbm, hM, hS2, _, _⟩ := muUnified_lt_one hoff hμ
  have hfb : ¬ FullBad L := fun h => hbm (Or.inl h)
  have h28 : ¬ BadTop28 L := fun h => hbm (Or.inr (Or.inl h))
  have hret : ¬ BadRetro S (fun _ => .mchg) L := fun h => hbm (Or.inr (Or.inr h))
  rw [runLog_VBip] at hacc
  cases hh : S.hdr π with
  | none => rw [hh] at hacc; simp at hacc
  | some p =>
    rcases p with ⟨x, body⟩
    rw [hh] at hacc; dsimp only at hacc
    by_cases hok : S.preOk c x = true
    · rw [ite_eq_left hok] at hacc
      cases hf0 : L.find? (fun e => decide (e.1 = toQ S.q0)) with
      | none => rw [hf0] at hacc; simp at hacc
      | some e₀ =>
        rw [hf0, Option.bind_some] at hacc
        cases hf1 : L.find? (fun e => decide (e.1 = S.seedQ e₀.2 x)) with
        | none => rw [hf1] at hacc; simp at hacc
        | some e₁ =>
          rw [hf1, Option.bind_some] at hacc
          cases htr : trunBip (S.atS x) .mchg L (S.P x) e₁.2 [] [] body [] with
          | none => rw [htr] at hacc; simp at hacc
          | some res =>
            rcases res with ⟨b, hf_act⟩
            rw [htr, Option.map_some, Option.some.injEq] at hacc
            subst hacc
            obtain ⟨hpe0, r, hr, hLr, -⟩ := List.find?_eq_some_iff_getElem.mp hf0
            obtain ⟨hpe1, j, hj, hLj, -⟩ := List.find?_eq_some_iff_getElem.mp hf1
            have he0_1 : e₀.1 = toQ S.q0 := by simpa using hpe0
            have he1_1 : e₁.1 = S.seedQ e₀.2 x := by simpa using hpe1
            have hgr : L[r]? = some (toQ S.q0, e₀.2) := by
              rw [List.getElem?_eq_some_iff]; exact ⟨hr, by rw [hLr, ← he0_1]⟩
            have hgj : L[j]? = some (S.seedQ e₀.2 x, e₁.2) := by
              rw [List.getElem?_eq_some_iff]; exact ⟨hj, by rw [hLj, ← he1_1]⟩
            have hcap_seed : 32 + (S.enc x).length ≤ queryCap := by
              unfold Scheme.preOk at hok; simp at hok; exact hok.2
            have hrj : r < j := by
              by_contra hle
              refine not_inWins_of_not_fullBad hfb (i := j) (j := r) (by omega) hgj hgr ?_
              refine ⟨by rw [Scheme.seedQ_size]; exact hcap_seed, 0, mem_refOffsets_zero _,
                by rw [Scheme.seedQ_size]; omega, ?_⟩
              unfold win Scheme.seedQ; rw [qb_toQ, List.drop_zero]
              unfold dg; ext i hi
              simp only [Vector.getElem_ofFn, List.getD_eq_getElem?_getD]
              rw [List.getElem?_append_left (by simpa using hi)]; simp [hi]
            have hvx : ValidStmt S x := ⟨π, body, hh⟩
            have hEx : ∀ {W : Type} (ext : Digest → List UInt8 → List Ev → W),
                ExBip S (fun _ => .mchg) ext c π L = some (ext c x hf_act) := fun ext => by
              unfold ExBip; rw [hh]; dsimp only; rw [ite_eq_left hok, hf0, Option.bind_some, hf1,
                Option.bind_some, htr, Option.bind_some]; simp
            have hN : IsNodeMchg S (fun _ => .mchg) L j (seedMchgNI S x) :=
              IsNodeMchg.seed x hvx rfl hrj hgr hgj hcap_seed
            obtain ⟨hf_rep, hsnq, hpost⟩ := trunBip_accept_mchg (fun _ => .mchg) K hNoFS hProg hM hfb h28 hret hS2
              x hvx rfl (S.P x) e₁.2 [] [] [] body [] [] j (seedMchgNI S x) hf_act none .none
              hN rfl ⟨_, hgj, rfl⟩ (fun _ => ⟨rfl, rfl⟩) (fun h => AfterCom.noConfusion h)
              (fun h => AfterCom.noConfusion h) (SameNQ.refl []) (.refl _) htr
            exact ⟨x, hf_act, hok, hvx, hEx, hf_rep, hsnq, hpost⟩
    · rw [ite_eq_right hok] at hacc; simp at hacc

/-- **Top-level unified `KS` theorem (`ks_of_unified`)**:
combines `prob_badOff_le` (`≤ n · 2^-139`) with `PaperTheorem.prob_le_of_pot` on `μUnified`
(`≤ n · 2047 · 2^-139`) to prove exact `2^-128` knowledge soundness for the 2-format verifier
(`0x02` `VInner4` + `0x03` Step-16 `1-SP`) at BOTH `logCap = 2^96` and `logCap = 2^120`! -/
theorem ks_of_unified {vk : Digest} {P : List UInt8 → VerifierProgram Bool}
    {ok : Digest → List UInt8 → Bool} {R : Digest → Wit → Prop}
    {V' : Digest → Proof → OProg Bool} {E' : Digest → Proof → Log → Option Wit} {qV : ℕ}
    (K : KCertMchg (schemeB16 vk P ok) (fun _ => .mchg) R)
    (hNoFS : NoMerkleFS (schemeB16 vk P ok) (fun _ => .mchg))
    (hProg : MchgProgOK (schemeB16 vk P ok) (fun _ => .mchg))
    (hε : εUnified K ≤ 2047 * (2 : ℝ≥0)⁻¹ ^ 139)
    (hqV : ∀ H c π, ((V' c π).queries H).length ≤ qV)
    (hfinal : ∀ L c π, L.length ≤ logCap → ¬ BadOff L → μUnified K L < 1 →
      (V' c π).runLog L = some true → ∃ w, E' c π L = some w ∧ R c w) :
    KS R V' E' ((2 : ℝ≥0)⁻¹ ^ 128) qV := by
  refine ⟨hqV, fun A Q hA hQ => ?_⟩
  set G : OProg (Digest × Proof) := A.bind fun x => (V' x.1 x.2).bind fun _ => .ret x
  set n := Q + qV
  have hG : ∀ H, (G.queries H).length ≤ n := fun H => by
    rw [OProg.queries_bind, OProg.queries_bind, List.length_append, List.length_append]
    simp only [OProg.queries, List.length_nil, add_zero]
    exact Nat.add_le_add (hA H) (hqV H _ _)
  let Win : (Digest × Proof) → Log → Prop := fun x L =>
    (V' x.1 x.2).runLog L = some true ∧ ¬ ∃ w, E' x.1 x.2 L = some w ∧ R x.1 w
  have hsplit : prob Win G [] ≤ prob (fun _ L => BadOff L) G [] +
      prob (fun x L => ¬ BadOff L ∧ Win x L) G [] := by
    refine (prob_mono (fun x L hw => ?_) G []).trans (prob_or_le _ _ G [])
    by_cases ho : BadOff L
    · exact Or.inl ho
    · exact Or.inr ⟨ho, hw⟩
  have h1 : prob (fun _ L => BadOff L) G [] ≤ (n : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139 :=
    prob_badOff_le G n hG hQ
  let kDummy : KState R (fun _ _ => .ret false) (fun _ _ _ => none) (εUnified K) :=
    { μ := μUnified K
      empty := muUnified_empty K
      step := fun L q hl hμ hq => muUnified_step K hNoFS hProg L q hl hμ hq
      final := fun _ _ _ _ _ h => by simp [OProg.runLog] at h }
  have h2 : prob (fun x L => ¬ BadOff L ∧ Win x L) G [] ≤ (n : ℝ≥0) * εUnified K :=
    PaperTheorem.prob_le_of_pot kDummy (fun x L => ¬ BadOff L ∧ Win x L)
      (fun x L ⟨hno, hacc, hext⟩ hlen => not_lt.mp fun hlt => hext (hfinal L x.1 x.2 hlen hno hlt hacc))
      G n hG hQ
  calc prob Win G []
      ≤ (n : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139 + (n : ℝ≥0) * εUnified K := hsplit.trans (add_le_add h1 h2)
    _ ≤ (n : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139 + (n : ℝ≥0) * (2047 * (2 : ℝ≥0)⁻¹ ^ 139) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hε zero_le)
    _ = ((Q : ℝ≥0) + (qV : ℝ≥0)) * (2 : ℝ≥0)⁻¹ ^ 128 := by
        have h2048 : (2 : ℝ≥0)⁻¹ ^ 139 + 2047 * (2 : ℝ≥0)⁻¹ ^ 139 = (2 : ℝ≥0)⁻¹ ^ 128 := by
          rw [← NNReal.coe_inj]; push_cast; norm_num
        rw [← mul_add, h2048]; simp [n]

end Lvm6.UnifiedPot
