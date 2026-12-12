-- Shape B typed claims on the B stack (Idea 024: direct `S_flat`, `σ′`, `com`, `KS` region claims + the Hotwire
-- lookup's read-sum and seed-value claims).
import Lvm6PhBTySpec
import Lvm6NodeBReloc
import Lvm6MultiaffPhases

/-!
# Shape B's typed claims on the stack

* `pW Ti s y`: the P17 stack word of region word `y` of source `s` (`com`/`ks`: `C_main`; `sflat`/`σ′`:
  the `C_rec` window at `recOff`, read as `0` beyond it).
* `wtB t n X`: the B-stack weight of P17 word `n` of copy `t` (`eq(X, vB t n)`, `0` when unmapped).
* **`regClaimB Ti s ry2 v`**: `Σ_t eq([t_y], t)·Σ_{y, src y = s} eq(r_y, y)·eq(X, vB t (pW s y))`.
* **`claimsOnStackB Ti out`**: `region total :: out.cl`, `out.cl` the lookup's `[read sum, seed value]`
  claims.
* **`claimsB_of_outTrue`**: `OutTrueB` ⇒ every claim holds on the B stack at 23 variables.
* `isMA_wtB`, `isMA_regSumB`, `isMA_regClaimB`: the weights are multiaffine (the stack-level statement over
  `claimsOnStackB` is `Lvm6PhBSpecTyF`'s).
-/

set_option autoImplicit false

namespace Lvm6.PhB

open Lvm (FE2 FK)
open Lvm.Loop Lvm.Typed Lvm.E2V Lvm.E2T LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier
open Lvm6.Ty (TInst6 regSumT regSumW zwE L6 toPair
  boolPt_eq_bitsF colOf regSumW_congr regSumW_mul sum_regSumW src?_mem kG_ofBF64)
open Lvm6.NodeB (vB viewB viewB_eq_vB)
open Finset

/-! ## Words and weights -/

/-- The P17 stack word of region word `y` of source `s`. -/
def pW (Ti : TInst6) (s : YSrc) (y : ℕ) : ℕ :=
  match s with
  | .com => Ti.comW y
  | .ks => Ti.ksW y
  | .sflat => if Ti.sflatW y < 2 ^ 18 then Ty.recOff + Ti.sflatW y else 0
  | .sigma => if Ti.sigmaW y < 2 ^ 18 then Ty.recOff + Ti.sigmaW y else 0
  | _ => 0

/-- Copy `t`'s B-stack weight of P17 word `n`. -/
def wtB (t n : ℕ) (X : List E2) : E2 := (vB t n).elim 0 fun i ↦ eqAtF X i

/-- **A region claim of shape B**: both copies, split by `t_y = ry2[21]`, at `r_y = ry2[0..21]`. -/
def regClaimB (Ti : TInst6) (s : YSrc) (ry2 : List E2) (v : E2) : Lvm6.StackClaim6 :=
  (fun X ↦ ∑ t ∈ range 2, cB (ry2.getD yVars 0) t * regSumT Ti (· == s) (fun y ↦ wtB t (pW Ti s y) X)
    (ry2.take yVars), v)

/-- Add the weights before the stack batch. The wiring equation fixes all
four coefficients to one, so the total has a single opening target. -/
def regionTotalB (Ti : TInst6) (ry2 : List E2) (v : E2) : Lvm6.StackClaim6 :=
  (fun X ↦ (regClaimB Ti .com ry2 0).1 X + (regClaimB Ti .sflat ry2 0).1 X +
    (regClaimB Ti .sigma ry2 0).1 X + (regClaimB Ti .ks ry2 0).1 X, v)

def claimsOnStackB (Ti : TInst6) (out : OutB) : List Lvm6.StackClaim6 :=
  regionTotalB Ti out.ry2 (sumF out.rv) :: out.cl

/-! ## The index map stays in the B stack -/

theorem vB_lt {t w i : ℕ} (ht : t < 2) (h : vB t w = some i) : i < 2 ^ 23 := by
  unfold vB at h
  dsimp only at h
  split_ifs at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    first
    | omega
    | (split_ifs <;> omega)
    | (simp only [NodeB.stB, SPB.streamSlotB]; split_ifs <;> omega)
    | exact NodeB.comB_lt ht (by omega)

theorem viewB_ge (t : ℕ) (q : Lvm6.Stack) {n : ℕ} (hn : 2 ^ 24 ≤ n) : viewB t q n = 0 := by
  unfold viewB
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega)]

theorem viewB_zero (t : ℕ) (q : Lvm6.Stack) : viewB t q 0 = 0 := by
  unfold viewB
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega)]

/-- **The cube sum of one weight**: copy `t`'s weight of `n` against the stack reads the view at `n`. -/
theorem sum_wtB {μ : ℕ} (hμ : 23 ≤ μ) {t : ℕ} (ht : t < 2) (n : ℕ) (q : Lvm6.Stack) :
    ∑ x ∈ range (2 ^ μ), wtB t n (bitsF x μ) * algebraMap K E2 (q x) = algebraMap K E2 (viewB t q n) := by
  rw [viewB_eq_vB]
  unfold wtB
  cases hv : vB t n with
  | none => simp
  | some i =>
    have hi : i < 2 ^ μ := lt_of_lt_of_le (vB_lt ht hv) (Nat.pow_le_pow_right (by norm_num) hμ)
    simp only [Option.elim]
    rw [Finset.sum_eq_single i]
    · rw [eqAtF_bitsF_lt hi hi, if_pos rfl, one_mul]
    · intro x hx hne
      rw [eqAtF_bitsF_lt (Finset.mem_range.mp hx) hi, if_neg (Ne.symm hne), zero_mul]
    · intro h; exact absurd (Finset.mem_range.mpr hi) h

/-! ## Region claims -/

/-- **A region claim of shape B holds iff the copy-split region sum of the views is its value.** -/
theorem holds_regClaimBG {μ : ℕ} (hμ : 23 ≤ μ) (Ti : TInst6) (s : YSrc) (ry2 : List E2) (v : E2)
    (q : Lvm6.Stack) :
    Lvm6.StackClaim6.Holds μ (regClaimB Ti s ry2 v) q ↔
      ∑ t ∈ range 2, cB (ry2.getD yVars 0) t * regSumT Ti (· == s)
        (fun y ↦ algebraMap K E2 (viewB t q (pW Ti s y))) (ry2.take yVars) = v := by
  unfold Lvm6.StackClaim6.Holds regClaimB
  refine Eq.congr_left ?_
  dsimp only
  rw [Fin.sum_univ_eq_sum_range (fun x ↦ (∑ t ∈ range 2, cB (ry2.getD yVars 0) t * regSumT Ti (· == s)
    (fun y ↦ wtB t (pW Ti s y) (Lvm6.boolPt μ x)) (ry2.take yVars)) * algebraMap K E2 (q x)) (2 ^ μ)]
  simp only [boolPt_eq_bitsF, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht2 : t < 2 := Finset.mem_range.mp ht
  simp only [mul_assoc, ← Finset.mul_sum]
  congr 1
  simp only [regSumT, regSumW_mul]
  rw [sum_regSumW]
  refine regSumW_congr Ti _ fun reg _ _ i _ ↦ ?_
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [sum_wtB hμ ht2]

theorem holds_regClaimB (Ti : TInst6) (s : YSrc) (ry2 : List E2) (v : E2) (q : Lvm6.Stack) :
    Lvm6.StackClaim6.Holds 23 (regClaimB Ti s ry2 v) q ↔
      ∑ t ∈ range 2, cB (ry2.getD yVars 0) t * regSumT Ti (· == s)
        (fun y ↦ algebraMap K E2 (viewB t q (pW Ti s y))) (ry2.take yVars) = v :=
  holds_regClaimBG le_rfl Ti s ry2 v q

variable (Ti : TInst6) (pwA : ℕ → FK) (pwB : E2 → ℕ → FK)

/-- Copy `t`'s word at a region word of source `s ∈ {com, ks, sflat, σ′}` is the view's at `pW s`. -/
theorem zwE_view (pB : List E2) (q : Column 23 × Column 18) (t : ℕ) (s : YSrc)
    (hs : s = .com ∨ s = .ks ∨ s = .sflat ∨ s = .sigma) {y : ℕ} (hy : Ti.src? y = some s) :
    Ty.zwE (zzB Ti pwA pwB pB q t) y = algebraMap K E2 (viewB t (sOfB q) (pW Ti s y)) := by
  unfold zzB pOfB toPair Ty.zwE TInst6.zOf
  rcases hs with rfl | rfl | rfl | rfl
  · simp only [hy, pW]
    rw [kG_ofBF64]
    congr 1
    unfold TInst6.comCell
    simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs with h
    · simp [colOf]
    · rw [viewB_ge t _ (by simpa using h)]
  · simp only [hy, pW]
    rw [kG_ofBF64]
    congr 1
    unfold TInst6.comCell
    simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs with h
    · simp [colOf]
    · rw [viewB_ge t _ (by simpa using h)]
  · simp only [hy, pW]
    rw [kG_ofBF64]
    congr 1
    unfold TInst6.comCell
    by_cases h : Ti.sflatW y < 2 ^ 18
    · have h' : Ti.sflatW y < 2 ^ L6.nuRec := h
      rw [dif_pos h', if_pos h]
      simp [colOf]
    · have h' : ¬ Ti.sflatW y < 2 ^ L6.nuRec := h
      rw [dif_neg h', if_neg h, viewB_zero]
      rfl
  · simp only [hy, pW]
    rw [kG_ofBF64]
    congr 1
    unfold TInst6.comCell
    by_cases h : Ti.sigmaW y < 2 ^ 18
    · have h' : Ti.sigmaW y < 2 ^ L6.nuRec := h
      rw [dif_pos h', if_pos h]
      simp [colOf]
    · have h' : ¬ Ti.sigmaW y < 2 ^ L6.nuRec := h
      rw [dif_neg h', if_neg h, viewB_zero]
      rfl

/-- **The region values of `OutTrueB` are the claims' values.** -/
theorem regB_eq (hTi : Ti.Ok) (pB : List E2) (q : Column 23 × Column 18) (s : YSrc)
    (hs : s = .com ∨ s = .ks ∨ s = .sflat ∨ s = .sigma) (ry : List E2) (ty : E2) :
    regB Ti pwA pwB pB s ry ty q = ∑ t ∈ range 2, cB ty t * regSumT Ti (· == s)
      (fun y ↦ algebraMap K E2 (viewB t (sOfB q) (pW Ti s y))) ry := by
  have hc : ∀ t, regSumT Ti (· == s) (Ty.zwE (zzB Ti pwA pwB pB q t)) ry = regSumT Ti (· == s)
      (fun y ↦ algebraMap K E2 (viewB t (sOfB q) (pW Ti s y))) ry := fun t ↦ by
    unfold regSumT
    refine regSumW_congr Ti _ fun reg hreg hS i hi ↦ ?_
    have hS' : reg.src = s := by simpa using hS
    rw [zwE_view Ti pwA pwB pB q t s hs (by rw [src?_mem Ti hTi hreg hi, hS'])]
  unfold regB
  rw [Finset.sum_range_succ, Finset.sum_range_one, hc 0, hc 1]

/-! ## All the typed claims -/

/-- One opening is equivalent to the exact committed term used by the wiring check. -/
theorem holds_regionTotalB (hTi : Ti.Ok) (pB : List E2) (out : OutB) (q : Column 23 × Column 18) :
    Lvm6.StackClaim6.Holds 23 (regionTotalB Ti out.ry2 (sumF out.rv)) (sOfB q) ↔
      RegsB Ti pwA pwB pB (out.ry2.take yVars) (out.ry2.getD yVars 0) out.rv q := by
  have part (s : YSrc) (hs : s = .com ∨ s = .ks ∨ s = .sflat ∨ s = .sigma) :
      ∑ x : Fin (2 ^ 23), (regClaimB Ti s out.ry2 0).1 (Lvm6.boolPt 23 x) *
          algebraMap K E2 (sOfB q x) =
        regB Ti pwA pwB pB s (out.ry2.take yVars) (out.ry2.getD yVars 0) q :=
    (holds_regClaimB Ti s out.ry2 _ (sOfB q)).mpr
      (regB_eq Ti pwA pwB hTi pB q s hs _ _).symm
  simp only [Lvm6.StackClaim6.Holds, regionTotalB, add_mul, Finset.sum_add_distrib, RegsB]
  rw [part .com (by simp), part .sflat (by simp), part .sigma (by simp), part .ks (by simp)]
  exact eq_comm

theorem claimsB_of_outTrue (hTi : Ti.Ok) (pB : List E2) (out : OutB)
    (q : Column 23 × Column 18) (h : OutTrueB Ti pwA pwB pB out q) :
    ∀ c ∈ claimsOnStackB Ti out, Lvm6.StackClaim6.Holds 23 c (sOfB q) := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact (holds_regionTotalB Ti pwA pwB hTi pB out q).mpr h.1
  · exact h.2.1 c hc

/-! ## Multiaffinity -/

theorem isMA_wtB (ν t n : ℕ) : IsMA ν (wtB t n) := by
  unfold wtB
  cases vB t n with
  | none => exact isMA_const 0 ν
  | some i => exact isMA_eqAtF ν i

theorem isMA_regSumB (s : YSrc) (r : List E2) (ν t : ℕ) :
    IsMA ν (fun X ↦ regSumT Ti (· == s) (fun y ↦ wtB t (pW Ti s y) X) r) := by
  refine (isMA_listSum (fun reg X ↦ if (reg.src == s) = true then ((List.range (2 ^ reg.log)).map
    fun i ↦ eqAtF r (reg.base + i) * wtB t (pW Ti s (reg.base + i)) X).sum else 0) Ti.lay.yregs
      fun reg _ ↦ ?_).congr fun X _ ↦ by simp only [regSumT, regSumW]
  by_cases hS : (reg.src == s) = true
  · exact (isMA_listSum (fun i X ↦ eqAtF r (reg.base + i) * wtB t (pW Ti s (reg.base + i)) X)
      (List.range (2 ^ reg.log)) fun i _ ↦ (isMA_wtB ν t _).smul _).congr fun X _ ↦ by simp [hS]
  · exact (isMA_const 0 ν).congr fun X _ ↦ by simp [hS]

theorem isMA_regClaimB (s : YSrc) (ry2 : List E2) (v : E2) (ν : ℕ) : IsMA ν (regClaimB Ti s ry2 v).1 := by
  have h0 := IsMA.smul (cB (ry2.getD yVars 0) 0) (isMA_regSumB Ti s (ry2.take yVars) ν 0)
  have h1 := IsMA.smul (cB (ry2.getD yVars 0) 1) (isMA_regSumB Ti s (ry2.take yVars) ν 1)
  refine (IsMA.add h0 h1).congr ?_
  intro X _
  unfold regClaimB
  dsimp only
  rw [Finset.sum_range_succ, Finset.sum_range_one]

end Lvm6.PhB
