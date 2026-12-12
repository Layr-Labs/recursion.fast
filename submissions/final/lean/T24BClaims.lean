/-
  CryptoOps RECURSION (2026-12-11), Shape-B certificate work at T24 on PR #78 (`85abf755`): what the T24 region
  claims mean on the B stack, and their multiaffinity.

  Twins of PR #78's `Lvm6PhBClaims` (`sum_wtB`, `holds_regClaimBG`, `holds_regClaimB`, `viewB_ge`, `viewB_zero`,
  `isMA_wtB`, `isMA_regSumB`, `isMA_regClaimB`) for `T24BReg`'s `wtB24` / `regClaimB24` and R11's frozen
  `viewB24` / `pW24` (`T24B.lean`).

  * **`sum_wtB24`**: copy `t`'s weight of node word `n`, summed against the stack, reads the T24 view at `n`.
  * **`holds_regClaimB24`**: a T24 region claim holds on the B stack iff the copy-split region sum of the T24 views
    is its value.
  * `viewB24_ge`, `viewB24_zero`: the view is `0` past `2^24` and at word `0`.
  * **`isMA_regClaimB24`**, **`ma_regClaimsB24`**: the four region claims of `claimsOnStackB24` are multiaffine (at
    every arity); the lookup claims `out.cl` are the typed program's own (`MAOKB.typed`).

  Model-assisted (claude-opus-5-5); human-directed.
-/
import T24BReg

set_option autoImplicit false

namespace Lvm6.V.T24B

open Lvm (FE2 FK)
open Lvm.Loop Lvm.Typed Lvm.E2V Lvm.E2T LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier
open Lvm6.Ty (TInst6 regSumT regSumW zwE L6 toPair
  boolPt_eq_bitsF colOf regSumW_congr regSumW_mul sum_regSumW src?_mem kG_ofBF64)
open Lvm6.NodeB (viewB24)
open Lvm6.NodeB.R11F (viewB24_of_vB24 vB24_lt)
open Finset

/-- The T24 view as `vB24`'s read (`viewB_eq_vB`, by definition). -/
theorem viewB24_eq_vB24 (t : ℕ) (q : Lvm6.Stack) (w : ℕ) : viewB24 t q w = (vB24 t w).elim 0 q := rfl

theorem viewB24_ge (t : ℕ) (q : Lvm6.Stack) {n : ℕ} (hn : 2 ^ 24 ≤ n) : viewB24 t q n = 0 := by
  rw [viewB24_eq_vB24]
  unfold vB24
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega)]
  rfl

theorem viewB24_zero (t : ℕ) (q : Lvm6.Stack) : viewB24 t q 0 = 0 := by
  rw [viewB24_eq_vB24]
  unfold vB24
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega)]
  rfl

/-- **The cube sum of one T24 weight** reads the T24 view (`sum_wtB`). -/
theorem sum_wtB24 {μ : ℕ} (hμ : 23 ≤ μ) {t : ℕ} (ht : t < 2) (n : ℕ) (q : Lvm6.Stack) :
    ∑ x ∈ range (2 ^ μ), wtB24 t n (bitsF x μ) * algebraMap K E2 (q x) = algebraMap K E2 (viewB24 t q n) := by
  rw [viewB24_eq_vB24]
  unfold wtB24
  cases hv : vB24 t n with
  | none => simp
  | some i =>
    have hi : i < 2 ^ μ := lt_of_lt_of_le (vB24_lt ht hv) (Nat.pow_le_pow_right (by norm_num) hμ)
    simp only [Option.elim]
    rw [Finset.sum_eq_single i]
    · rw [eqAtF_bitsF_lt hi hi, if_pos rfl, one_mul]
    · intro x hx hne
      rw [eqAtF_bitsF_lt (Finset.mem_range.mp hx) hi, if_neg (Ne.symm hne), zero_mul]
    · intro h; exact absurd (Finset.mem_range.mpr hi) h

/-- **A T24 region claim holds iff the copy-split region sum of the T24 views is its value** (`holds_regClaimBG`). -/
theorem holds_regClaimBG24 {μ : ℕ} (hμ : 23 ≤ μ) (Ti : TInst6) (s : YSrc) (ry2 : List E2) (v : E2)
    (q : Lvm6.Stack) :
    Lvm6.StackClaim6.Holds μ (regClaimB24 Ti s ry2 v) q ↔
      ∑ t ∈ range 2, PhB.cB (ry2.getD yVars 0) t * regSumT Ti (· == s)
        (fun y ↦ algebraMap K E2 (viewB24 t q (pW24 Ti s y))) (ry2.take yVars) = v := by
  unfold Lvm6.StackClaim6.Holds regClaimB24
  refine Eq.congr_left ?_
  dsimp only
  rw [Fin.sum_univ_eq_sum_range (fun x ↦ (∑ t ∈ range 2, PhB.cB (ry2.getD yVars 0) t * regSumT Ti (· == s)
    (fun y ↦ wtB24 t (pW24 Ti s y) (Lvm6.boolPt μ x)) (ry2.take yVars)) * algebraMap K E2 (q x)) (2 ^ μ)]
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
  rw [sum_wtB24 hμ ht2]

theorem holds_regClaimB24 (Ti : TInst6) (s : YSrc) (ry2 : List E2) (v : E2) (q : Lvm6.Stack) :
    Lvm6.StackClaim6.Holds 23 (regClaimB24 Ti s ry2 v) q ↔
      ∑ t ∈ range 2, PhB.cB (ry2.getD yVars 0) t * regSumT Ti (· == s)
        (fun y ↦ algebraMap K E2 (viewB24 t q (pW24 Ti s y))) (ry2.take yVars) = v :=
  holds_regClaimBG24 le_rfl Ti s ry2 v q

/-! ## Multiaffinity -/

theorem isMA_wtB24 (ν t n : ℕ) : IsMA ν (wtB24 t n) := by
  unfold wtB24
  cases vB24 t n with
  | none => exact isMA_const 0 ν
  | some i => exact isMA_eqAtF ν i

theorem isMA_regSumB24 (Ti : TInst6) (s : YSrc) (r : List E2) (ν t : ℕ) :
    IsMA ν (fun X ↦ regSumT Ti (· == s) (fun y ↦ wtB24 t (pW24 Ti s y) X) r) := by
  refine (isMA_listSum (fun reg X ↦ if (reg.src == s) = true then ((List.range (2 ^ reg.log)).map
    fun i ↦ eqAtF r (reg.base + i) * wtB24 t (pW24 Ti s (reg.base + i)) X).sum else 0) Ti.lay.yregs
      fun reg _ ↦ ?_).congr fun X _ ↦ by simp only [regSumT, regSumW]
  by_cases hS : (reg.src == s) = true
  · exact (isMA_listSum (fun i X ↦ eqAtF r (reg.base + i) * wtB24 t (pW24 Ti s (reg.base + i)) X)
      (List.range (2 ^ reg.log)) fun i _ ↦ (isMA_wtB24 ν t _).smul _).congr fun X _ ↦ by simp [hS]
  · exact (isMA_const 0 ν).congr fun X _ ↦ by simp [hS]

theorem isMA_regClaimB24 (Ti : TInst6) (s : YSrc) (ry2 : List E2) (v : E2) (ν : ℕ) :
    IsMA ν (regClaimB24 Ti s ry2 v).1 := by
  have h0 := IsMA.smul (PhB.cB (ry2.getD yVars 0) 0) (isMA_regSumB24 Ti s (ry2.take yVars) ν 0)
  have h1 := IsMA.smul (PhB.cB (ry2.getD yVars 0) 1) (isMA_regSumB24 Ti s (ry2.take yVars) ν 1)
  refine (IsMA.add h0 h1).congr ?_
  intro X _
  unfold regClaimB24
  dsimp only
  rw [Finset.sum_range_succ, Finset.sum_range_one]

/-- **The four T24 region claims are multiaffine**; the rest of `claimsOnStackB24` is the lookup's `out.cl`. -/
theorem ma_regClaimsB24 (Ti : TInst6) (out : PhB.OutB) (μ : ℕ) :
    ∀ c ∈ claimsOnStackB24 Ti out, c ∈ out.cl ∨ c.Multiaffine μ := by
  intro c hc
  simp only [claimsOnStackB24, List.cons_append, List.nil_append, List.mem_cons] at hc
  rcases hc with rfl | rfl | rfl | rfl | hc
  · exact Or.inr (isMA_regClaimB24 Ti _ _ _ μ).multiaffine
  · exact Or.inr (isMA_regClaimB24 Ti _ _ _ μ).multiaffine
  · exact Or.inr (isMA_regClaimB24 Ti _ _ _ μ).multiaffine
  · exact Or.inr (isMA_regClaimB24 Ti _ _ _ μ).multiaffine
  · exact Or.inl hc

end Lvm6.V.T24B
