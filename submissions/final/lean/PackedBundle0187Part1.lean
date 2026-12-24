import PackedBundle0183
import PackedBundle0178
import PackedBundle0176

section ScopeLvm6VBOod
-- New for H6 (shape B, helper L1e); L14: the two OOD pairs of a shape-B history. Shape B's §6.1 draws two
-- independent `M = 23`-coordinate points in one group (`G(0) D(45)`: 46 draws, `z₀` the first 23, `z₀'` the next 23),
-- then reads `y₀` and `y₀'`: after the commitment, the bind and the nonce, the points sit at offsets 3 and 26 and the
-- values at offsets 49 and 50. Imports only `Lvm6WhirIface`, so the seam module `Lvm6WOBOpen` can use it.


/-!
# The OOD pair at shape B

* `oodZB h` (the first 23 draws after the commitment, its bind and the nonce), `oodZB1 h` (the next 23),
  `oodYB h`, `oodYB1 h` (the two reads after them), **`claim0B h = (eqPt z₀, y₀)`**,
  **`claim1B h = (eqPt z₀', y₀')`**, **`HasOodB h`** (the 51 events of §6.1 are in), `HasOodB.append`,
  **`claim0B_append`**, **`claim1B_append`**, `firstCommit_pre` (a commit-free prefix shifts the position).
-/

set_option autoImplicit false

namespace Lvm6.Whir

open LeanVM.Parameters LeanVM.Protocol.Compile

/-- The first shape-B OOD point: the first 21 draws after the commitment and nonce (no `.B` separator). -/
def oodZB (h : List Ev) : List E2 := ((h.drop (firstCommit h + 2)).take 21).map evVal

/-- The second shape-B OOD point: the next 21 draws of the same group. -/
def oodZB1 (h : List Ev) : List E2 := ((h.drop (firstCommit h + 23)).take 21).map evVal

/-- The first shape-B OOD value: the first read after the group. -/
def oodYB (h : List Ev) : E2 := (h[firstCommit h + 44]?.map evVal).getD 0

/-- The second shape-B OOD value: the second read after the group. -/
def oodYB1 (h : List Ev) : E2 := (h[firstCommit h + 45]?.map evVal).getD 0

/-- **Claim 0 of a shape-B history**: `q̃(z₀) = y₀` on 21 variables. -/
def claim0B (h : List Ev) : StackClaim6 := (fun pt ↦ eqPt (oodZB h) pt, oodYB h)

/-- **Claim 1 of a shape-B history**: `q̃(z₀') = y₀'` on 21 variables. -/
def claim1B (h : List Ev) : StackClaim6 := (fun pt ↦ eqPt (oodZB1 h) pt, oodYB1 h)

/-- The shape-B history holds its OOD answers (§6.1's 46 events: commit, nonce, 42 draws, 2 reads). -/
def HasOodB (h : List Ev) : Prop := commits h ≠ [] ∧ firstCommit h + 46 ≤ h.length

theorem HasOodB.append {h : List Ev} (hp : HasOodB h) (l : List Ev) : HasOodB (h ++ l) :=
  ⟨by rw [commits_app]; exact fun he ↦ hp.1 (List.append_eq_nil_iff.mp he).1, by
    rw [firstCommit_append l hp.1, List.length_append]; have := hp.2; omega⟩

theorem claim0B_append {h : List Ev} (hp : HasOodB h) (l : List Ev) : claim0B (h ++ l) = claim0B h := by
  have hf := firstCommit_append l hp.1
  have hl := hp.2
  unfold claim0B oodZB oodYB
  rw [hf, List.getElem?_append_left (by omega), List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by simp; omega)]

theorem claim1B_append {h : List Ev} (hp : HasOodB h) (l : List Ev) : claim1B (h ++ l) = claim1B h := by
  have hf := firstCommit_append l hp.1
  have hl := hp.2
  unfold claim1B oodZB1 oodYB1
  rw [hf, List.getElem?_append_left (by omega), List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by simp; omega)]

/-- A commit-free prefix shifts the first commitment. -/
theorem firstCommit_pre : ∀ {p : List Ev} (l : List Ev), commits p = [] →
    firstCommit (p ++ l) = p.length + firstCommit l
  | [], l, _ => by simp
  | Ev.commit _ _ _ :: _, _, hc => by simp [commits] at hc
  | Ev.read _ :: es, l, hc => by
    simp only [List.cons_append, firstCommit, List.length_cons]
    rw [firstCommit_pre l (by simpa [commits] using hc)]; omega
  | Ev.sample _ :: es, l, hc => by
    simp only [List.cons_append, firstCommit, List.length_cons]
    rw [firstCommit_pre l (by simpa [commits] using hc)]; omega
  | Ev.grind _ :: es, l, hc => by
    simp only [List.cons_append, firstCommit, List.length_cons]
    rw [firstCommit_pre l (by simpa [commits] using hc)]; omega
  | Ev.query _ :: es, l, hc => by
    simp only [List.cons_append, firstCommit, List.length_cons]
    rw [firstCommit_pre l (by simpa [commits] using hc)]; omega

end Lvm6.Whir

end ScopeLvm6VBOod

section ScopeSubfield32NumT




namespace Lvm6.Subfield32.Deployed
open Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir.AffineCombiner Finset
open scoped ENNReal NNReal
theorem eOod2T_tailE2_le {ko ℓ h κ' ℓ' h' kq t c : ℕ} {hκ : 0 + ℓ' + κ' = ko + 1}
    {hko : ko + 1 < 64} {hℓ : 1 ≤ ℓ} {hℓ' : ℓ ≤ 64} {hh : h ≤ 64} {hh' : h' ≤ 64} {hc : 0 < c}
    {hch : c * h ≤ 128} {ht : t ≤ (kq + 1) * c} (T Lst : ℕ)
    (hadm : Params17BS.oodPairOK Lst (ko + 1) T = true) :
    eOod2T (tailE2 ko ℓ h κ' ℓ' h' kq t c hκ hko hℓ hℓ' hh hh' hc hch ht) T Lst ≤
      Params17BS.εIB_enn := by
  have hn := Params17BS.oodPair_le_εI hadm
  have hc' : ((((Lst.choose 2 * (ko + 1) ^ 2 * T : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 320 : ℝ≥0) : ℝ≥0∞) ≤
      ((Params17BS.εIB : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_le_coe.mpr hn
  rw [Params17BS.εIB_coe] at hc'
  simp only [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_inv_two, ENNReal.coe_natCast,
    ENNReal.coe_ofNat] at hc'
  refine le_of_eq_of_le ?_ hc'
  show thrP T * ((Lst.choose 2 * (ko + 1) ^ 2 : ℕ) : ℝ≥0∞) / (Fintype.card E2 : ℝ≥0∞) ^ 2 = _
  simp only [card_E2, thrP_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
  rw [div_eq_mul_inv, ← pow_mul, ENNReal.inv_pow]
  ring


theorem eQry2T_tailE2_le {ko ℓ h κ' ℓ' h' kq t c : ℕ} {hκ : 0 + ℓ' + κ' = ko + 1}
    {hko : ko + 1 < 64} {hℓ : 1 ≤ ℓ} {hℓ' : ℓ ≤ 64} {hh : h ≤ 64} {hh' : h' ≤ 64} {hc : 0 < c}
    {hch : c * h ≤ 128} {ht : t ≤ (kq + 1) * c} (T Lst A : ℕ)
    (hq : 2048 * T * ((A - 1) ^ t * 2 ^ 128 + (t + 2) * Lst * (2 ^ h) ^ t) ≤ Params17BS.epsIBNum * 2 ^ 64 * (2 ^ h) ^ t) :
    eQry2T (tailE2 ko ℓ h κ' ℓ' h' kq t c hκ hko hℓ hℓ' hh hh' hc hch ht) T Lst A ≤
      Params17BS.εIB_enn := by
  have := qryT_le (n := 2 ^ h) (a := (t + 2) * Lst) (by positivity) hq
  unfold eQry2T
  rw [card_E2]
  exact this


theorem eFinT_finE2_le {κ ℓ h kq t c : ℕ} {hκ : κ < 64} {hℓ : 1 ≤ ℓ} {hℓ' : ℓ ≤ 64} {hh : h ≤ 64}
    {hc : 0 < c} {hch : c * h ≤ 128} {ht : t ≤ (kq + 1) * c} (T A : ℕ)
    (hq : 2048 * T * ((A - 1) ^ t * 2 ^ 128) ≤ Params17BS.epsIBNum * 2 ^ 64 * (2 ^ h) ^ t) :
    eFinT (finE2 κ ℓ h kq t c hκ hℓ hℓ' hh hc hch ht) T A ≤ Params17BS.εIB_enn := by
  have := qryT_le (n := 2 ^ h) (a := 0) (by positivity) (by simpa only [zero_mul, add_zero] using hq)
  simp only [Nat.cast_zero, ENNReal.zero_div, zero_add] at this
  exact this

theorem ePosT_tailE2_le {ko ℓ h κ' ℓ' h' kq t c : ℕ} {hκ : 0 + ℓ' + κ' = ko + 1}
    {hko : ko + 1 < 64} {hℓ : 1 ≤ ℓ} {hℓ' : ℓ ≤ 64} {hh : h ≤ 64} {hh' : h' ≤ 64} {hc : 0 < c}
    {hch : c * h ≤ 128} {ht : t ≤ (kq + 1) * c} (T Aeff : ℕ)
    (hq : 2048 * T * ((Aeff - 1) ^ t * 2 ^ 128) ≤ Params17BS.epsIBNum * 2 ^ 64 * (2 ^ h) ^ t) :
    ePosT (tailE2 ko ℓ h κ' ℓ' h' kq t c hκ hko hℓ hℓ' hh hh' hc hch ht) T Aeff ≤
      Params17BS.εIB_enn := by
  have := qryT_le (n := 2 ^ h) (a := 0) (by positivity) (by simpa only [zero_mul, add_zero] using hq)
  simp only [Nat.cast_zero, ENNReal.zero_div, zero_add] at this
  exact this

theorem eLamT_tailE2_le {ko ℓ h κ' ℓ' h' kq t c : ℕ} {hκ : 0 + ℓ' + κ' = ko + 1}
    {hko : ko + 1 < 64} {hℓ : 1 ≤ ℓ} {hℓ' : ℓ ≤ 64} {hh : h ≤ 64} {hh' : h' ≤ 64} {hc : 0 < c}
    {hch : c * h ≤ 128} {ht : t ≤ (kq + 1) * c} (T Lst : ℕ)
    (hadm : Params17BS.lamOKT t 2 Lst T = true) :
    eLamT (tailE2 ko ℓ h κ' ℓ' h' kq t c hκ hko hℓ hℓ' hh hh' hc hch ht) T Lst ≤
      Params17BS.εIB_enn := by
  have h1 : 2048 * T * (0 ^ 1 * 2 ^ 128 + (t + 2) * Lst * 1 ^ 1) ≤ Params17BS.epsIBNum * 2 ^ 64 * 1 ^ 1 := by
    simp only [Params17BS.lamOKT, Params17BS.admitsT, decide_eq_true_eq] at hadm
    linarith
  have h2 := qryT_le (n := 1) (w := 1) (B := 0) (a := (t + 2) * Lst) (by decide) h1
  unfold eLamT
  simpa only [tailE2, card_E2, Nat.cast_zero, ENNReal.zero_div, zero_pow (by decide : 1 ≠ 0), add_zero] using h2

theorem eQry2TMchg_tailE2_le {ko ℓ h κ' ℓ' h' kq t c : ℕ} {hκ : 0 + ℓ' + κ' = ko + 1}
    {hko : ko + 1 < 64} {hℓ : 1 ≤ ℓ} {hℓ' : ℓ ≤ 64} {hh : h ≤ 64} {hh' : h' ≤ 64} {hc : 0 < c}
    {hch : c * h ≤ 128} {ht : t ≤ (kq + 1) * c} (T Lst Aeff : ℕ)
    (hq : 2048 * T * ((Aeff - 1) ^ t * 2 ^ 128 + 2 * (t + 2) * Lst * (2 ^ h) ^ t) ≤ Params17BS.epsIBNum * 2 ^ 64 * (2 ^ h) ^ t) :
    eQry2TMchg (tailE2 ko ℓ h κ' ℓ' h' kq t c hκ hko hℓ hℓ' hh hh' hc hch ht) T Lst Aeff ≤
      Params17BS.εIB_enn := by
  have := qryT_le (n := 2 ^ h) (a := 2 * (t + 2) * Lst) (by positivity) hq
  unfold eQry2TMchg
  rw [card_E2]
  exact this

end Lvm6.Subfield32.Deployed

end ScopeSubfield32NumT
