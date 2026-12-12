import G3PTapeSpec
import Lvm6KTree

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 1500000

namespace R9T24

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (laneWord)
open Lvm.E2V Lvm6 Lvm6.K
open Lvm.ASM (εS)
open RecursionFast Finset
open scoped ENNReal

/-- The output lane of a tape row, computed directly from its input. -/
def outW24 (κ : ℕ) (q : Stack) (x m : ℕ) : K := laneWord (keccakF1600 (inTree κ q x)) m

theorem outW24_eq (N : ℕ) (q : Stack) (x m : ℕ) :
    K.lane (outW24 (N + 1) q x m) = rowOut N q x m := by
  rw [outW24, Lvm.KSponge.keccakF1600_eq, inTree_eq_rowIn]
  rfl

def tabL24 (κ : ℕ) (Q : Stack) (δ : List K) (m k : ℕ) : E2 :=
  kF (Q (k + 2 ^ κ * m)) + kF (outW24 κ Q (2 * k) m) + (if k = 0 then kF (δ.getD m 0) else 0)

def tabR24 (κ : ℕ) (Q : Stack) (m k : ℕ) : E2 :=
  kF (Q (k + 2 ^ κ * (4 + m))) + kF (outW24 κ Q (2 * k + 1) m)

def wireTabs24 (κ : ℕ) (Q : Stack) (δ : List K) : List (ℕ → E2) :=
  (List.range 4).map (tabL24 κ Q δ) ++ (List.range 4).map (tabR24 κ Q)

theorem mem_wireTabs24 {κ : ℕ} {Q : Stack} {δ : List K} {t : ℕ → E2} (ht : t ∈ wireTabs24 κ Q δ) :
    (∃ m < 4, t = tabL24 κ Q δ m) ∨ ∃ m < 4, t = tabR24 κ Q m := by
  simpa only [wireTabs24, List.mem_append, List.mem_map, List.mem_range, eq_comm] using ht

variable {β : Type}

def AliveR24 (κ : ℕ) (stk : β → Stack) (h : Digest) (R : β → Prop) (δ : List K) (pre : List E2) (q : β) : Prop :=
  pre.length ≤ κ - 1 ∧ (∀ t ∈ wireTabs24 κ (stk q) δ, ZeroOnF t pre (κ - 1)) ∧ RootOk κ (stk q) h ∧ R q

def AliveU24 (κ : ℕ) (stk : β → Stack) (h : Digest) (R : β → Prop) (δ : List K) (ρ dd : List E2)
    (u : E2) (q : β) : Prop :=
  WireOk κ (stk q) δ ρ dd ∧ RootOk κ (stk q) h ∧
    (∀ m < 4, stepMleK κ (u :: ρ) (fun x ↦ outW24 κ (stk q) x m) = (oLow u dd).getD m 0) ∧ R q

theorem treeOkAt_of_aliveR24 {N : ℕ} {stk : β → Stack} {h : Digest} {R : β → Prop} {δ : List K} {q : β}
    (ha : AliveR24 (N + 1) stk h R δ [] q) : TreeOkAt N (stk q) h ∧ R q := by
  obtain ⟨_, hz, hroot, hR⟩ := ha
  have hab : ∀ t ∈ wireTabs24 (N + 1) (stk q) δ, ∀ r < 2 ^ N, t r = 0 := by
    intro t ht
    exact (zeroOnF_nil t N).mp (by simpa only [Nat.add_sub_cancel] using hz t ht)
  refine ⟨⟨fun r hr hb m hm ↦ ?_, fun r hr m hm ↦ ?_, fun m hm ↦ ?_⟩, hR⟩
  · have htab : tabL24 (N + 1) (stk q) δ m ∈ wireTabs24 (N + 1) (stk q) δ :=
      List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.2 hm))
    have hh := hab _ htab r (by simpa only [Nat.add_sub_cancel] using hb)
    rw [tabL24, ite_eq_right (by omega), add_zero] at hh
    rw [slot, kF_inj (eq_of_add_zero hh), outW24_eq]
  · have htab : tabR24 (N + 1) (stk q) m ∈ wireTabs24 (N + 1) (stk q) δ :=
      List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.2 hm))
    have hh := hab _ htab r (by simpa only [Nat.add_sub_cancel] using hr)
    rw [tabR24] at hh
    rw [slot, kF_inj (eq_of_add_zero hh), outW24_eq]
  · rw [slot, zero_add, hroot m hm]
    rfl

theorem aliveR24_escape {N : ℕ} (stk : β → Stack) (h : Digest) (R : β → Prop) (δ : List K)
    (acc : List E2) (q : β) (hq : ¬ AliveR24 (N + 1) stk h R δ acc q) :
    avgE (fun c ↦ indE (powOK 0 c ∧ AliveR24 (N + 1) stk h R δ (acc ++ [e2OfE c]) q)) ≤ errG 0 1 := by
  have zero_bound : ∀ (P : E → Prop), (∀ c, ¬ P c) → avgE (fun c ↦ indE (P c)) ≤ errG 0 1 :=
    fun P hP ↦ (avgE_le_of_le fun c ↦ (indE_of_not (hP c)).le).trans zero_le
  have hN : N + 1 - 1 = N := by omega
  simp only [AliveR24, hN] at hq ⊢
  by_cases hl : acc.length < N
  · by_cases hRR : RootOk (N + 1) (stk q) h ∧ R q
    · have : ¬ ∀ t ∈ wireTabs24 (N + 1) (stk q) δ, ZeroOnF t acc N :=
        fun hz ↦ hq ⟨hl.le, hz, hRR.1, hRR.2⟩
      push_neg at this
      obtain ⟨t, ht, hnz⟩ := this
      exact (avgE_mono fun c ↦ indE_mono fun hc ↦ ⟨hc.1, hc.2.2.1 t ht⟩).trans
        (zeroOnG_escape (g := 0) (by norm_num) t hl hnz)
    · exact zero_bound _ fun c hc ↦ hRR ⟨hc.2.2.2.1, hc.2.2.2.2⟩
  · exact zero_bound _ fun c hc ↦ by
      have := hc.2.1
      rw [List.length_append, List.length_singleton] at this
      omega

theorem aliveU24_escape {N g : ℕ} (hg : g ≤ 64) (stk : β → Stack) (h : Digest) (R : β → Prop)
    (δ : List K) {ρ : List E2} (hρ : ρ.length = N) (dd : List E2) (q : β)
    (hq : ¬ AliveR24 (N + 1) stk h R δ ρ q) :
    avgE (fun c ↦ indE (powOK g c ∧ AliveU24 (N + 1) stk h R δ ρ dd (e2OfE c) q)) ≤ errG g 1 := by
  have zero_bound : ∀ (P : E → Prop), (∀ c, ¬ P c) → avgE (fun c ↦ indE (P c)) ≤ errG g 1 :=
    fun P hP ↦ (avgE_le_of_le fun c ↦ (indE_of_not (hP c)).le).trans zero_le
  have h2 : (2 : E2) = 0 := CharTwo.two_eq_zero
  by_cases hW : WireOk (N + 1) (stk q) δ ρ dd ∧ RootOk (N + 1) (stk q) h ∧ R q
  swap
  · exact zero_bound _ fun c hc ↦ hW ⟨hc.2.1, hc.2.2.1, hc.2.2.2.2⟩
  obtain ⟨⟨hWL, hWR⟩, hroot, hR⟩ := hW
  have hN : N + 1 - 1 = N := by omega
  have : ¬ ∀ t ∈ wireTabs24 (N + 1) (stk q) δ, ZeroOnF t ρ N := fun hz ↦
    hq ⟨by rw [hρ]; omega, by rwa [hN], hroot, hR⟩
  push_neg at this
  obtain ⟨t, ht, hnz⟩ := this
  rw [zeroOnF_full _ hρ] at hnz
  set Q := stk q
  rcases mem_wireTabs24 ht with ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩
  · -- (W) left
    set S := ∑ k ∈ range (2 ^ N), eqAtF ρ k * kF (Q (k + 2 ^ (N + 1) * m))
    set D0 := ∑ k ∈ range (2 ^ N), eqAtF ρ k * kF (outW24 (N + 1) Q (2 * k) m)
    set D1 := ∑ k ∈ range (2 ^ N), eqAtF ρ k * kF (outW24 (N + 1) Q (2 * k + 1) m)
    have hsum : ∑ k ∈ range (2 ^ N), eqAtF ρ k * tabL24 (N + 1) Q δ m k =
        S + D0 + eqAtF ρ 0 * kF (δ.getD m 0) := by
      simp only [tabL24, mul_add, Finset.sum_add_distrib, sum_eq_mul_ite, S, D0]
    have hS : S = dd.getD m 0 + eqAtF ρ 0 * kF (δ.getD m 0) := by
      rw [← hWL m hm, stepMle_rowpt Q hρ (by omega)]
    refine affine_escape hg (a := dd.getD m 0 + D0) (b := dd.getD (4 + m) 0 + D1)
      (fun hab ↦ hnz (by rw [hsum, hS]; linear_combination hab.1 + eqAtF ρ 0 * kF (δ.getD m 0) * h2))
      (fun u ↦ AliveU24 (N + 1) stk h R δ ρ dd u q) fun u hu ↦ ?_
    have := hu.2.2.1 m hm
    rw [stepMle_cons u hρ, oLow_getD u dd hm] at this
    linear_combination this + ((1 + u) * dd.getD m 0 + u * dd.getD (4 + m) 0) * h2
  · -- (W) right
    set S := ∑ k ∈ range (2 ^ N), eqAtF ρ k * kF (Q (k + 2 ^ (N + 1) * (4 + m)))
    set D0 := ∑ k ∈ range (2 ^ N), eqAtF ρ k * kF (outW24 (N + 1) Q (2 * k) m)
    set D1 := ∑ k ∈ range (2 ^ N), eqAtF ρ k * kF (outW24 (N + 1) Q (2 * k + 1) m)
    have hsum : ∑ k ∈ range (2 ^ N), eqAtF ρ k * tabR24 (N + 1) Q m k = S + D1 := by
      simp only [tabR24, mul_add, Finset.sum_add_distrib, S, D1]
    have hS : S = dd.getD (4 + m) 0 := by
      rw [← hWR m hm, stepMle_rowpt Q hρ (by omega)]
    refine affine_escape hg (a := dd.getD m 0 + D0) (b := dd.getD (4 + m) 0 + D1)
      (fun hab ↦ hnz (by rw [hsum, hS]; exact hab.2))
      (fun u ↦ AliveU24 (N + 1) stk h R δ ρ dd u q) fun u hu ↦ ?_
    have := hu.2.2.1 m hm
    rw [stepMle_cons u hρ, oLow_getD u dd hm] at this
    linear_combination this + ((1 + u) * dd.getD m 0 + u * dd.getD (4 + m) 0) * h2

end R9T24
