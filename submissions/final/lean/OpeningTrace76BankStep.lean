import OpeningTrace76Draw
section ScopePackedMeanBank
namespace Packed674.Opening76Bank
open RecursionFast Lvm.Bip Lvm6.Params17BS Lvm6.Whir
open Lvm.FS (Bytes qb toQ dg win FullBad fullBadCount not_fullBad_nil not_fullBad_of_append
  full_bad_step_frac chalOf chalOf_sum)
open Multiproof.TruncatedMerkle (trimDigest trimDigest_idempotent satisfying mem_satisfying
  card_fiber_le card_trim_fiber card_filter_mem_le trimFiberCap)
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8000
set_option exponentiation.threshold 10000
attribute [local irreducible] Finset.univ
private theorem four_mul_le_sq (x y : ℕ) : 4 * (x * y) ≤ (x + y) ^ 2 := by
  zify
  nlinarith [sq_nonneg ((x : ℤ) - (y : ℤ))]
private theorem bank_beta_table_ok : ∀ p ∈ ragMchgTruncDepths,
    1895 * 2 ^ 238 * ((baseAllow p.1 + 2 ^ (height p.1 - p.2)) ^ drawsOf p.1 - (baseAllow p.1) ^ drawsOf p.1) ≤
      1600 * 2 ^ (mchgBitWidth (bytes p.1 p.2)) * (baseAllow p.1) ^ drawsOf p.1 := by
  have h : ragMchgTruncDepths.all (fun p =>
      decide (1895 * 2 ^ 238 * ((baseAllow p.1 + 2 ^ (height p.1 - p.2)) ^ drawsOf p.1 -
          (baseAllow p.1) ^ drawsOf p.1) ≤
        1600 * 2 ^ (mchgBitWidth (bytes p.1 p.2)) * (baseAllow p.1) ^ drawsOf p.1)) = true := by
    decide +kernel
  intro p hp
  exact of_decide_eq_true (List.all_eq_true.mp h p hp)
def bankUnits (L : Log) (q : ByteArray) : ℕ :=
  if L = [] then 0
  else match classify q with
    | some (_, _, _, _, w) => if w < 31 then 1600 else 0
    | none => 0
open Classical in
theorem bankMchg_step {L : Log} {q : ByteArray} (hl : L.length < logCap) :
    ∑ a : Digest, bankMchg (L ++ [(q, a)]) ≤
      (bankMchg L + (bankUnits L q : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139) * 2 ^ 256 := by
  by_cases hnil : L = []
  · subst hnil
    simp only [List.nil_append, bankMchg_single, Finset.sum_const_zero, zero_le]
  cases hm : classify q with
  | none =>
    have hle : ∀ a : Digest, bankMchg (L ++ [(q, a)]) ≤ bankMchg L := fun a =>
      le_trans le_self_add (bankMchg_snoc_release hl hm a).le
    calc ∑ a : Digest, bankMchg (L ++ [(q, a)])
        ≤ ∑ _a : Digest, bankMchg L := Finset.sum_le_sum fun a _ => hle a
      _ = (bankMchg L + (bankUnits L q : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139) * 2 ^ 256 := by
          unfold bankUnits; rw [ite_eq_right hnil, hm]
          rw [Finset.sum_const, Finset.card_univ, fintype_card_digest, nsmul_eq_mul, mul_comm,
            Nat.cast_pow, Nat.cast_ofNat, Nat.cast_zero, zero_mul, add_zero]
  | some v =>
    rcases v with ⟨isInt, tree, d, j, bw⟩
    have hb := classify_bounds hm
    by_cases hbw : bw < 31
    · have hd1 : 1 ≤ d := by
        by_contra h0
        have hd0 : d = 0 := by omega
        subst hd0
        have : bw = 32 := hb.2.2.2.1.trans (by simp [bytes])
        omega
      have hbw_eq : bw = bytes tree d := hb.2.2.2.1
      have hp : (tree, d) ∈ ragMchgTruncDepths :=
        ragMem_mchgTruncDepths hb.1 hd1 hb.2.1 (by simpa [← hbw_eq, show mchgTopBytes = 31 by decide] using hbw)
      obtain ⟨hbw32,hbwMin,hbwMax⟩ := BitGrade.limits (bytes_ok tree d)
      set term : ℕ → Log → ℝ≥0 := fun t X =>
        εDraw * ((logCap - X.length : ℕ) : ℝ≥0) * (bankMult t (truncHitWeight t X) - 1)
      have hbank_eq : ∀ X : Log, bankMchg X = ∑ t ∈ Finset.range 3, term t X := fun X => by
        unfold bankMchg logExcess treeExcess term
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => by ring
      simp_rw [hbank_eq (L ++ [(q, _)]), hbank_eq L]
      rw [Finset.sum_comm]
      have hmem3 : tree ∈ Finset.range 3 := Finset.mem_range.mpr hb.1
      rw [← Finset.add_sum_erase _ _ hmem3]
      have hother : ∀ t ∈ (Finset.range 3).erase tree,
          ∑ a : Digest, term t (L ++ [(q, a)]) ≤ term t L * 2 ^ 256 := by
        intro t ht
        have hne : t ≠ tree := Finset.ne_of_mem_erase ht
        have heach : ∀ a : Digest, term t (L ++ [(q, a)]) ≤ term t L := fun a => by
          dsimp only [term]
          rw [truncHitWeight_snoc_unchanged a (fun _ _ _ _ h _ => by
            rw [hm, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
            exact hne h.2.1.symm)]
          rw [List.length_append, List.length_singleton]
          gcongr
          omega
        calc ∑ a : Digest, term t (L ++ [(q, a)])
            ≤ ∑ _a : Digest, term t L := Finset.sum_le_sum fun a _ => heach a
          _ = term t L * 2 ^ 256 := by
              rw [Finset.sum_const, Finset.card_univ, fintype_card_digest, nsmul_eq_mul, mul_comm,
                Nat.cast_pow, Nat.cast_ofNat]
      set H0 := truncHitWeight tree L
      set w := 2 ^ (height tree - d)
      set W := bankMult tree H0
      set φ := bankMult tree w - 1
      set β : ℝ≥0 := (1600 : ℝ≥0) / 1895
      set c := L.length * 2 ^ (256 - mchgBitWidth (bytes tree d))
      set hit : Digest → Prop := fun a => ragIsMchgHitAtNode L tree d j q a
      have hc_card : (Finset.univ.filter hit).card ≤ c := by
        have hsub : Finset.univ.filter hit ⊆
            satisfying fun a => trimMchg (bytes tree d) a ∈ ragExposedMchg L tree d j := by
          intro a ha
          rw [mem_satisfying]
          exact (Finset.mem_filter.mp ha).2.choose_spec.2
        calc (Finset.univ.filter hit).card
            ≤ (satisfying fun a => trimMchg (bytes tree d) a ∈ ragExposedMchg L tree d j).card :=
              Finset.card_le_card hsub
          _ ≤ (ragExposedMchg L tree d j).card * 2 ^ (mchgDropBits (bytes tree d)) :=
              card_filter_mem_le _ _ _ (card_trimMchg_any_fiber hbw32)
          _ ≤ ragMchgNodePool tree d j L * 2 ^ (256 - mchgBitWidth (bytes tree d)) := by
              exact Nat.mul_le_mul_right _ ragCard_exposedMchg_le_nodePool
          _ ≤ c := Nat.mul_le_mul_right _ (ragMchgNodePool_le_length hd1 L)
      have hlog120 : logCap = 2 ^ 120 := by unfold logCap; decide
      have hcM : c ≤ 2 ^ 256 := by
        have hl2 : L.length ≤ 2 ^ (mchgBitWidth (bytes tree d)) := by
          have h1 : L.length ≤ 2 ^ 120 := by omega
          exact h1.trans (Nat.pow_le_pow_right (by decide) (by omega))
        calc c = L.length * 2 ^ (256 - mchgBitWidth (bytes tree d)) := rfl
          _ ≤ 2 ^ (mchgBitWidth (bytes tree d)) * 2 ^ (256 - mchgBitWidth (bytes tree d)) := Nat.mul_le_mul_right _ hl2
          _ = 2 ^ 256 := by rw [← pow_add]; congr 1; omega
      have hB0 : ∀ a : Digest, ¬ hit a →
          term tree (L ++ [(q, a)]) ≤ εDraw * ((logCap - L.length - 1 : ℕ) : ℝ≥0) * (W - 1) := by
        intro a hna
        have hsame : truncHitWeight tree (L ++ [(q, a)]) = H0 := by
          unfold H0 truncHitWeight
          refine Finset.sum_congr rfl fun k hk => ?_
          have hno : ∀ j', ¬ ragIsMchgHitAtNode L tree (k + 1) j' q a := by
            rintro j' ⟨isInt', hmq', hmem'⟩
            have hmq_eq := hmq'.symm.trans hm
            simp only [Option.some.injEq, Prod.mk.injEq] at hmq_eq
            obtain ⟨_, _, hdk, rfl, _⟩ := hmq_eq
            subst hdk
            exact hna ⟨isInt', hmq', hmem'⟩
          unfold ragMchgNodeHits
          rw [ragMchgHitNodes_snoc_nohit hno]
        dsimp only [term, W]
        rw [List.length_append, List.length_singleton, hsame,
          show logCap - (L.length + 1) = logCap - L.length - 1 by omega]
      have hB1 : ∀ a : Digest, hit a →
          term tree (L ++ [(q, a)]) ≤ εDraw * ((logCap - L.length - 1 : ℕ) : ℝ≥0) * (W * (1 + φ) - 1) := by
        intro a ha
        have hle_H : truncHitWeight tree (L ++ [(q, a)]) ≤ H0 + w := by
          unfold H0 truncHitWeight
          set S := (Finset.range (height tree)).filter (fun k => bytes tree (k + 1) < 31)
          have hmemS : d - 1 ∈ S := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
            simpa [show d - 1 + 1 = d by omega, ← hbw_eq] using hbw
          rw [← Finset.add_sum_erase _ _ hmemS,
            ← Finset.add_sum_erase S (fun k => ragMchgNodeHits tree (k + 1) L * 2 ^ (height tree - (k + 1))) hmemS]
          have hrest : ∀ k ∈ S.erase (d - 1),
              ragMchgNodeHits tree (k + 1) (L ++ [(q, a)]) = ragMchgNodeHits tree (k + 1) L := by
            intro k hk
            have hne_k : k ≠ d - 1 := Finset.ne_of_mem_erase hk
            have hno : ∀ j', ¬ ragIsMchgHitAtNode L tree (k + 1) j' q a := by
              rintro j' ⟨isInt', hmq', _⟩
              have hmq_eq := hmq'.symm.trans hm
              simp only [Option.some.injEq, Prod.mk.injEq] at hmq_eq
              have : d = k + 1 := hmq_eq.2.2.1.symm
              omega
            unfold ragMchgNodeHits
            rw [ragMchgHitNodes_snoc_nohit hno]
          rw [Finset.sum_congr rfl fun k hk => by rw [hrest k hk]]
          have hd_eq : d - 1 + 1 = d := by omega
          have hhit_d : ragMchgNodeHits tree d (L ++ [(q, a)]) ≤ ragMchgNodeHits tree d L + 1 := by
            unfold ragMchgNodeHits
            rw [ragMchgHitNodes_snoc_hit hb.2.2.1 ha]
            exact Finset.card_insert_le _ _
          rw [hd_eq]
          have hmul : ragMchgNodeHits tree d (L ++ [(q, a)]) * w ≤ ragMchgNodeHits tree d L * w + w := by
            simpa [Nat.add_mul] using Nat.mul_le_mul_right w hhit_d
          dsimp only [w] at hmul ⊢
          omega
        dsimp only [term]
        rw [List.length_append, List.length_singleton,
          show logCap - (L.length + 1) = logCap - L.length - 1 by omega]
        refine mul_le_mul_of_nonneg_left (tsub_le_tsub_right ?_ 1) (by positivity)
        exact (bankMult_mono tree hle_H).trans (bankMult_add_le tree H0 w)
      have hβ : (c : ℝ≥0) / ((2 ^ 256 : ℕ) : ℝ≥0) * ((logCap - L.length - 1 : ℕ) : ℝ≥0) * φ ≤ β := by
        have hamgm : L.length * (logCap - L.length - 1) ≤ 2 ^ 238 := by
          have hsum : L.length + (logCap - L.length - 1) < 2 ^ 120 := by omega
          have h4 : 4 * (L.length * (logCap - L.length - 1)) ≤ (L.length + (logCap - L.length - 1)) ^ 2 :=
            four_mul_le_sq _ _
          have hsq : (L.length + (logCap - L.length - 1)) ^ 2 ≤ (2 ^ 120) ^ 2 :=
            Nat.pow_le_pow_left hsum.le 2
          have h240 : (2 ^ 120 : ℕ) ^ 2 = 4 * 2 ^ 238 := by norm_num
          omega
        have htab := bank_beta_table_ok (tree, d) hp
        dsimp only at htab
        set A := baseAllow tree
        set K := drawsOf tree
        have hAK_le : A ^ K ≤ (A + w) ^ K := Nat.pow_le_pow_left (Nat.le_add_right A w) K
        have hAK_pos : (0 : ℝ≥0) < (A : ℝ≥0) ^ K := by
          exact_mod_cast Nat.pow_pos (baseAllow_pos tree)
        have hφ_eq' : φ = (((A + w) ^ K - A ^ K : ℕ) : ℝ≥0) / ((A : ℝ≥0) ^ K) := by
          have hsub_cast : (((A + w) ^ K - A ^ K : ℕ) : ℝ≥0) =
              (((A + w : ℕ) : ℝ≥0) ^ K) - ((A : ℝ≥0) ^ K) := by
            rw [← NNReal.coe_inj]
            push_cast [Nat.cast_sub hAK_le]
            rfl
          rw [hsub_cast, tsub_div, div_self hAK_pos.ne', ← div_pow]
          rfl
        have hc_div : (c : ℝ≥0) / ((2 ^ 256 : ℕ) : ℝ≥0) * ((logCap - L.length - 1 : ℕ) : ℝ≥0) ≤
            ((2 ^ 238 : ℕ) : ℝ≥0) / ((2 ^ (mchgBitWidth (bytes tree d)) : ℕ) : ℝ≥0) := by
          have h256 : (2 ^ 256 : ℕ) = 2 ^ (mchgBitWidth (bytes tree d)) * 2 ^ (256 - mchgBitWidth (bytes tree d)) := by
            rw [← pow_add]; congr 1; omega
          dsimp only [c]
          rw [h256, Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ (by positivity), div_mul_eq_mul_div]
          gcongr
          exact_mod_cast hamgm
        calc (c : ℝ≥0) / ((2 ^ 256 : ℕ) : ℝ≥0) * ((logCap - L.length - 1 : ℕ) : ℝ≥0) * φ
            ≤ ((2 ^ 238 : ℕ) : ℝ≥0) / ((2 ^ (mchgBitWidth (bytes tree d)) : ℕ) : ℝ≥0) * φ := by gcongr
          _ = (((2 ^ 238 * ((A + w) ^ K - A ^ K) : ℕ) : ℝ≥0)) /
                (((2 ^ (mchgBitWidth (bytes tree d)) * A ^ K : ℕ) : ℝ≥0)) := by
              rw [hφ_eq', div_mul_div_comm]
              push_cast; rfl
          _ ≤ β := by
              dsimp only [β]
              have hden_pos : (0 : ℝ≥0) < ((2 ^ (mchgBitWidth (bytes tree d)) * A ^ K : ℕ) : ℝ≥0) := by
                exact_mod_cast Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) (Nat.pow_pos (baseAllow_pos tree))
              rw [div_le_div_iff₀ hden_pos (by norm_num)]
              have hnat : (2 ^ 238 * ((A + w) ^ K - A ^ K)) * 1895 ≤
                  1600 * (2 ^ (mchgBitWidth (bytes tree d)) * A ^ K) := by
                calc (2 ^ 238 * ((A + w) ^ K - A ^ K)) * 1895
                    = 1895 * 2 ^ 238 * ((A + w) ^ K - A ^ K) := by ring
                  _ ≤ 1600 * 2 ^ (mchgBitWidth (bytes tree d)) * A ^ K := htab
                  _ = 1600 * (2 ^ (mchgBitWidth (bytes tree d)) * A ^ K) := by ring
              have h1 : (1895 : ℝ≥0) = ((1895 : ℕ) : ℝ≥0) := by norm_num
              have h2 : (1600 : ℝ≥0) = ((1600 : ℕ) : ℝ≥0) := by norm_num
              rw [h1, h2, ← Nat.cast_mul, ← Nat.cast_mul]
              exact Nat.cast_le.mpr hnat
      have hβ1 : β ≤ 1 := by
        dsimp only [β]
        rw [← NNReal.coe_le_coe]; push_cast; norm_num
      have hmain := Lvm.Bank.bank_step_sum_le (A := Digest) (M := 2 ^ 256)
        fintype_card_digest (by positivity) hl (one_le_bankMult tree H0)
        (fun a => term tree (L ++ [(q, a)])) hit c hc_card hcM hB0 hB1 hβ hβ1
      have hεβ : εDraw * β = (bankUnits L q : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139 := by
        unfold bankUnits εDraw
        rw [ite_eq_right hnil, hm]
        dsimp only [β]
        rw [ite_eq_left hbw]
        rw [← NNReal.coe_inj]; push_cast; ring
      have hreassemble : term tree L + ∑ t ∈ (Finset.range 3).erase tree, term t L =
          ∑ t ∈ Finset.range 3, term t L :=
        Finset.add_sum_erase (Finset.range 3) (fun t => term t L) hmem3
      calc (∑ a : Digest, term tree (L ++ [(q, a)])) +
            ∑ t ∈ (Finset.range 3).erase tree, ∑ a : Digest, term t (L ++ [(q, a)])
          ≤ (term tree L + εDraw * β) * ((2 ^ 256 : ℕ) : ℝ≥0) +
              ∑ t ∈ (Finset.range 3).erase tree, term t L * 2 ^ 256 :=
            add_le_add hmain (Finset.sum_le_sum hother)
        _ = ((term tree L + ∑ t ∈ (Finset.range 3).erase tree, term t L) +
              (bankUnits L q : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139) * 2 ^ 256 := by
            rw [hεβ, ← Finset.sum_mul, Nat.cast_pow, Nat.cast_ofNat]
            ring
        _ = (∑ t ∈ Finset.range 3, term t L +
              (bankUnits L q : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139) * 2 ^ 256 := by
            rw [hreassemble]
    ·
      have hle : ∀ a : Digest, bankMchg (L ++ [(q, a)]) ≤ bankMchg L := fun a => by
        unfold bankMchg logExcess treeExcess
        have hsame : ∀ t ∈ Finset.range 3, truncHitWeight t (L ++ [(q, a)]) = truncHitWeight t L := by
          intro t _
          refine truncHitWeight_snoc_unchanged a (fun _ d' _ _ h hcond => ?_)
          rw [hm, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl, rfl, _, _⟩ := h
          exact hbw (hb.2.2.2.1.trans_lt hcond.2.2)
        rw [Finset.sum_congr rfl fun t ht => by rw [hsame t ht]]
        rw [List.length_append, List.length_singleton]
        gcongr
        omega
      calc ∑ a : Digest, bankMchg (L ++ [(q, a)])
          ≤ ∑ _a : Digest, bankMchg L := Finset.sum_le_sum fun a _ => hle a
        _ = (bankMchg L + (bankUnits L q : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139) * 2 ^ 256 := by
            unfold bankUnits; rw [ite_eq_right hnil, hm]; dsimp only; rw [ite_eq_right hbw]
            rw [Finset.sum_const, Finset.card_univ, fintype_card_digest, nsmul_eq_mul, mul_comm,
              Nat.cast_pow, Nat.cast_ofNat, Nat.cast_zero, zero_mul, add_zero]
end Packed674.Opening76Bank
end ScopePackedMeanBank
