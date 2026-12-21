-- H19 typed mini-bus facts, adapted from #140 G3R24BusFacts and G3R24Closure.
import R15Schedule
import R14Asm
import Lvm6NodeMbR
import Lvm6NodeAsmR

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

namespace Lvm6.Node.R14
open Lvm6.Ty (TInst6 L6)
structure TypedBusFacts24 (Ti : TInst6) : Prop where
  depth : ∀ t ∈ Ti.mbT, t.τ ≤ L6.μ
  sc : Lvm.M3.AllSc Ti.mbT
  layout : Lvm.M3.LayOk L6 Ti.mbT
  keys : Lvm.M3.KeysOk Ti.mbT
  fix : Lvm.M3.FixOk Ti.mbT
  mu : (Lvm.M3.inst L6 Ti.mbT depth).μBus = Lvm6.Mb.miniDepth



open Lvm Lvm.M3 Lvm6.Node.Mb Lvm6.Node.Ti

/-- Closed geometry of the generated T24 mini-bus, independent of its read addresses. -/
theorem mbGeometry24 :
    seedBlocks24.length ≤ 128 ∧ capTaus24.length ≤ 64 ∧
      seedBlocks24.all (fun q ↦ decide (q < 2 ^ 14)) = true ∧
      capTaus24.all (fun τ ↦ decide (τ ≤ mbτMax)) = true ∧
      Nat.clog 2 (seedBlocks24.length * 16 + (capTaus24.map (2 ^ ·)).sum) = Lvm6.Mb.miniDepth := by
  exact checkedPlan24.2.2.2

attribute [local irreducible] seedBlocks24 capTaus24

section Tables

variable (P : MbPar) (wa wv : ℕ → ℕ)

theorem mem_mbTOf24 {t : Tab} (ht : t ∈ mbTOf24 P wa wv) :
    (∃ i q, t = (seedArr24 P i q).tab ∧ i < seedBlocks24.length ∧ q ∈ seedBlocks24) ∨
      ∃ τ k, t = QTyped.readTab τ (alignW P τ (wa k)) (alignW P τ (wv k)) (cnt6 P k) ∧ τ ∈ capTaus24 ∧
        k < capTaus24.length := by
  rcases List.mem_append.mp ht with h | h
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    -- `Nat.add_zero` by rewriting, not by unfolding: a closed `l.length + 0` against `l.length` would make the
    -- kernel evaluate `seedBlocks24` (KDN).
    have hi := List.snd_lt_of_mem_zipIdx hx
    rw [Nat.add_zero] at hi
    exact Or.inl ⟨_, _, rfl, hi, List.fst_mem_of_mem_zipIdx hx⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    have hk := List.snd_lt_of_mem_zipIdx hx
    rw [Nat.add_zero] at hk
    exact Or.inr ⟨_, _, rfl, List.fst_mem_of_mem_zipIdx hx, hk⟩

/-- Every table reads or seeds. -/
theorem mbTOf24_sc : AllSc (mbTOf24 P wa wv) := by
  intro t ht
  rcases mem_mbTOf24 P wa wv ht with ⟨i, q, rfl, -, -⟩ | ⟨τ, k, rfl, -, -⟩
  · exact Or.inr (by simp [InArr.tab])
  · exact Or.inl (by simp [QTyped.readTab])

/-- Every key has one value limb. -/
theorem mbTOf24_keys : KeysOk (mbTOf24 P wa wv) := by
  intro t ht
  rcases mem_mbTOf24 P wa wv ht with ⟨i, q, rfl, -, -⟩ | ⟨τ, k, rfl, -, -⟩
  · refine ⟨fun r hr => by simp [InArr.tab] at hr, fun s hs => ?_⟩
    simp only [InArr.tab, List.mem_singleton] at hs
    subst hs; simp [seedArr24]
  · refine ⟨fun r hr => ?_, fun s hs => by simp [QTyped.readTab] at hs⟩
    simp only [QTyped.readTab, List.mem_singleton] at hr
    subst hr; simp [QTyped.readKey]

/-- **`FixOk`**: a seed's address column is its closed form (`inArr_eval_eq`); reads have no fixed column. -/
theorem mbTOf24_fix : FixOk (mbTOf24 P wa wv) := by
  intro t ht f ev hfe r hr
  rcases mem_mbTOf24 P wa wv ht with ⟨i, q, rfl, -, -⟩ | ⟨τ, k, rfl, -, -⟩
  · simp only [InArr.tab, seedArr24, InArr.vcols, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
      ColSrc.fix.injEq] at hfe
    obtain ⟨rfl, rfl⟩ := hfe
    exact inArr_eval_eq (seedArr24 P i q) r
  · simp [QTyped.readTab] at hfe

/-- **Tableless** (`mbLinB6`): no constraint, keys of single columns, every committed column on `C_main`. -/
theorem mbTOf24_lin : Lvm6.Mb.mbLinB6 (mbTOf24 P wa wv) = true := by
  simp only [Lvm6.Mb.mbLinB6, List.all_eq_true]
  intro t ht
  rcases mem_mbTOf24 P wa wv ht with ⟨i, q, rfl, -, -⟩ | ⟨τ, k, rfl, -, -⟩
  · simp [InArr.tab, seedArr24, InArr.vcols, Lvm6.Mb.cpolyLinB, CPoly.var]
  · simp [QTyped.readTab, QTyped.readKey, Lvm6.Mb.cpolyLinB, CPoly.var]

theorem mbTOf24_τ : ∀ t ∈ mbTOf24 P wa wv, t.τ ≤ mbτMax := by
  intro t ht
  rcases mem_mbTOf24 P wa wv ht with ⟨i, q, rfl, -, -⟩ | ⟨τ, k, rfl, hτ, -⟩
  · simp [InArr.tab, seedArr24, mbBlk6, mbτMax]
  · exact of_decide_eq_true (List.all_eq_true.mp mbGeometry24.2.2.2.1 τ hτ)

theorem pushLeaves_mbTOf24 :
    ((mbTOf24 P wa wv).map fun t ↦ (t.reads.length + t.seeds.length) * 2 ^ t.τ).sum =
      seedBlocks24.length * 16 + (capTaus24.map (2 ^ ·)).sum := by
  unfold mbTOf24
  generalize seedBlocks24 = seeds
  generalize capTaus24 = heights
  rw [List.map_append, List.sum_append]
  congr 1
  · simp only [List.map_map, Function.comp_def]
    have hs :
        seeds.zipIdx.map (fun x ↦
          ((seedArr24 P x.2 x.1).tab.reads.length + (seedArr24 P x.2 x.1).tab.seeds.length) *
            2 ^ (seedArr24 P x.2 x.1).tab.τ) = List.replicate seeds.length 16 := by
      rw [List.eq_replicate_iff]
      refine ⟨by simp, fun n hn => ?_⟩
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp hn
      simp [InArr.tab, seedArr24, mbBlk6]
    rw [hs, List.sum_replicate, smul_eq_mul]
  · rw [List.map_map]
    conv_rhs => rw [← List.zipIdx_map_fst 0 heights]
    rw [List.map_map]
    apply congrArg List.sum
    exact List.map_congr_left fun x _ => by simp [QTyped.readTab]

end Tables

theorem mbTOf24_layOk (lay : Lvm.Typed.Lay) (wa wv : ℕ → ℕ) :
    LayOk Ty.L6 (mbTOf24 (mbPar24 lay) wa wv) := by
  intro t ht c hc
  unfold Aligned
  have hr : Ty.L6.nuRec ≤ Ty.L6.nuMain := by decide
  let P := mbPar24 lay
  rcases mem_mbTOf24 P wa wv ht with ⟨i, q, rfl, hi, hq⟩ | ⟨τ, k, rfl, hτ, hk⟩
  · have hq' : q < 2 ^ 14 := of_decide_eq_true (List.all_eq_true.mp mbGeometry24.2.2.1 q hq)
    have hi' : i < 128 := hi.trans_le mbGeometry24.1
    simp only [InArr.tab, seedArr24, InArr.vcols, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, Tab.w, List.length_cons, List.length_nil] at hc ⊢
    simp only [streamIdx24, recOff24, fin6, mbBlk6]
    rcases c with _ | _ | _ | c
    · simp only [List.getElem?_cons_zero, Bool.false_eq_true, ↓reduceIte]
      change 16 ∣ 16 * q + 3670016 ∧ 16 * q + 3670016 + 16 ≤ 16777216 ∧ _
      change q < 16384 at hq'
      exact ⟨by omega, by omega, hr⟩
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Bool.false_eq_true, ↓reduceIte]
      change 16 ∣ 4194304 + 16 * i ∧ 4194304 + 16 * i + 16 ≤ 16777216 ∧ _
      exact ⟨by omega, by omega, hr⟩
    · simp
    · omega
  · have hτ' : τ ≤ mbτMax := of_decide_eq_true (List.all_eq_true.mp mbGeometry24.2.2.2.1 τ hτ)
    have hk' : k < 64 := hk.trans_le mbGeometry24.2.1
    have hng : mbτMax ≤ P.nu := by change 7 ≤ 24; decide
    have hca : 2 ^ mbτMax ∣ P.cnt0 + 2 ^ 12 := by change 128 ∣ 4194304 + 4096; decide
    have hdv : 2 ^ τ ∣ 2 ^ mbτMax := Nat.pow_dvd_pow 2 hτ'
    have h2 : 2 ^ τ ≤ 2 ^ mbτMax := Nat.pow_le_pow_right (by norm_num) hτ'
    have hal := alignW_ok P (hτ'.trans hng)
    simp only [QTyped.readTab, Tab.w, List.length_cons, List.length_nil] at hc ⊢
    rcases c with _ | _ | _ | c
    · simp only [List.getElem?_cons_zero, Bool.false_eq_true, ↓reduceIte]
      exact ⟨(hal _).1, (hal _).2, hr⟩
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Bool.false_eq_true, ↓reduceIte]
      exact ⟨(hal _).1, (hal _).2, hr⟩
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Bool.false_eq_true, ↓reduceIte, cnt6]
      refine ⟨Nat.dvd_add (hdv.trans hca) (Dvd.dvd.mul_right hdv k), ?_, hr⟩
      change 4194304 + 4096 + 128 * k + 2 ^ τ ≤ 16777216
      change 2 ^ τ ≤ 128 at h2
      omega
    · omega

/-- The exact tables used by H19 satisfy the typed mini-bus premises for every layout. -/
theorem typedBusFacts_progMbT24 (lay : Lvm.Typed.Lay) :
    TypedBusFacts24 (tiOfLM24 lay (progMbT24 lay)) := by
  let P := mbPar24 lay
  let Q := progOfSt (preQ24 lay st0Q).2
  let cw := wordsOf P (capCellsF Q) lay
  let wa : ℕ → ℕ := fun k ↦ (cw.getD k (0, 0)).1
  let wv : ℕ → ℕ := fun k ↦ (cw.getD k (0, 0)).2
  have hT : (tiOfLM24 lay (progMbT24 lay)).mbT = mbTOf24 P wa wv := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hT]
    exact fun t ht ↦ (mbTOf24_τ P wa wv t ht).trans (by decide)
  · rw [hT]
    exact mbTOf24_sc P wa wv
  · rw [hT]
    exact mbTOf24_layOk lay wa wv
  · rw [hT]
    exact mbTOf24_keys P wa wv
  · rw [hT]
    exact mbTOf24_fix P wa wv
  · rw [LeanVM.Protocol.M3Instance.μBus, pushLeaves_inst, hT, pushLeaves_mbTOf24]
    exact mbGeometry24.2.2.2.2

#print axioms typedBusFacts_progMbT24

end Lvm6.Node.R14
