/-
  CryptoOps RECURSION (2026-12-11), Shape-B certificate work at T24 on PR #78 (`85abf755`): the region-claim layer.

  Twins of PR #78's `Lvm6PhBClaims` (`pW`, `wtB`, `regClaimB`, `claimsOnStackB`), `Lvm6VTwBClaims`
  (`regClaimBF`, `regClaimBF_dec`, `claimsBF`, `claimsBF_dec`) and `Lvm6VTwBReg` (`regSum_someB`,
  `regClaimBFF_eq`, `claimsBFF_eq`) at the T24 placement (`T24B.vB24`, `T24B.pW24`, `C_rec` at slot 14), for R11's
  frozen `claimsBFF24` / `regChkB24` (`T24B.lean`).

  * `wtB24`, `regClaimB24`, **`claimsOnStackB24`**: shape B's typed stack claims at T24 (logical, over `E2`).
  * `regClaimBF24`, **`regClaimBF24_dec`**, `claimsBF24`, **`claimsBF24_dec`**: their word-field twins decode to them.
  * `regSum_someB24`, **`regClaimBFF24_eq`**, **`claimsBFF24_eq`**: the factored claims that the deployed verifier
    evaluates (`claimsBFF24`) are `claimsBF24` under the start-up check `regChkB24` (`flagB24`'s third conjunct).
    `regChkB24` checks `sflat` as well, so PR #78's `sflat_someB_affB` (which needs the parent's `StreamRegs6`)
    is not needed.

  Model-assisted (claude-opus-5-5); human-directed.
-/
import T24BView

set_option autoImplicit false

namespace Lvm6.V.T24B

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V Lvm.Typed Lvm.Loop
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ty (TInst6 regSumW regSumT)
open Lvm6.V (regSumF regAffB regSumF_eq)
open Finset

/-! ## Shape B's typed claims at T24 (`Lvm6PhBClaims`) -/

/-- Copy `t`'s B-stack weight of T24 node word `n` (`PhB.wtB` with `vB24`). -/
def wtB24 (t n : ℕ) (X : List E2) : E2 := (vB24 t n).elim 0 fun i ↦ eqAtF X i

/-- **A region claim of shape B at T24** (`PhB.regClaimB` with `pW24`, `wtB24`). -/
def regClaimB24 (Ti : TInst6) (s : YSrc) (ry2 : List E2) (v : E2) : Lvm6.StackClaim6 :=
  (fun X ↦ ∑ t ∈ range 2, PhB.cB (ry2.getD yVars 0) t * regSumT Ti (· == s) (fun y ↦ wtB24 t (pW24 Ti s y) X)
    (ry2.take yVars), v)

/-- **Shape B's typed claims on the stack at T24** (`PhB.claimsOnStackB`). -/
def claimsOnStackB24 (Ti : TInst6) (out : PhB.OutB) : List Lvm6.StackClaim6 :=
  [regClaimB24 Ti .sflat out.ry2 (out.rv.getD 1 0),
    regClaimB24 Ti .sigma out.ry2 (out.rv.getD 2 0),
    regClaimB24 Ti .com out.ry2 (out.rv.getD 0 0),
    regClaimB24 Ti .ks out.ry2 (out.rv.getD 3 0)] ++ out.cl

/-! ## Their word-field twins (`Lvm6VTwBClaims`) -/

/-- **A region claim of shape B at T24** in the word field (`regClaimBF` with `vB24`, `pW24`). -/
def regClaimBF24 (Ti : TInst6) (s : YSrc) (ry2 : List FE2) (v : FE2) : FClaim :=
  ⟨fun X => ∑ t ∈ range 2, eqAtF [ry2.getD yVars 0] t * regSumW Ti (· == s)
      (fun y => eqAtF (ry2.take yVars) y * (vB24 t (pW24 Ti s y)).elim 0 fun i => eqAtF X i), v⟩

theorem regClaimBF24_dec (Ti : TInst6) (s : YSrc) (ry2 : List FE2) (v : FE2) :
    (regClaimBF24 Ti s ry2 v).dec = regClaimB24 Ti s (ry2.map FE2.toE2) (FE2.toE2 v) := by
  simp only [FClaim.dec, regClaimBF24, regClaimB24, PhB.cB, regSumT, Prod.mk.injEq, and_true]
  funext X
  rw [← coe_tE, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_mul, coe_tE, toE2_regSumW, toE2_eqAtF]
  simp only [List.map_cons, List.map_nil, toE2_getD]
  congr 1
  unfold regSumW
  refine congrArg List.sum (List.map_congr_left fun reg _ => ?_)
  split
  · refine congrArg List.sum (List.map_congr_left fun y _ => ?_)
    dsimp only
    rw [toE2_mul', toE2_eqAtF, List.map_take, wtB24]
    cases vB24 t (pW24 Ti s _) with
    | none => simp [Option.elim, toE2_zero']
    | some i => simp only [Option.elim, toE2_eqAtF, map_toE2_ofE2]
  · rfl

/-- **Shape B's typed claims at T24** in the word field (`claimsBF`). -/
def claimsBF24 (Ti : TInst6) (o : OutBF) : List FClaim :=
  [regClaimBF24 Ti .sflat o.ry2 (o.rv.getD 1 0),
    regClaimBF24 Ti .sigma o.ry2 (o.rv.getD 2 0),
    regClaimBF24 Ti .com o.ry2 (o.rv.getD 0 0),
    regClaimBF24 Ti .ks o.ry2 (o.rv.getD 3 0)] ++ o.cl

theorem claimsBF24_dec (Ti : TInst6) (o : OutBF) :
    (claimsBF24 Ti o).map FClaim.dec = claimsOnStackB24 Ti (outBD o) := by
  simp only [claimsBF24, claimsOnStackB24, outBD, List.map_append, List.map_cons, List.map_nil,
    regClaimBF24_dec, toE2_getD]

/-! ## The factored claims the deployed verifier evaluates (`Lvm6VTwBReg`) -/

theorem regSum_someB24 (Ti : TInst6) (s : YSrc) (t : ℕ) (h : someB24 Ti s t = true) (r X : List FE2) :
    regSumW Ti (· == s) (fun y => eqAtF r y * eqAtF X (wB24 Ti s t y)) =
      regSumW Ti (· == s) (fun y => eqAtF r y * (vB24 t (pW24 Ti s y)).elim 0 fun i => eqAtF X i) := by
  unfold regSumW
  simp only [someB24, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, List.mem_range] at h
  refine congrArg List.sum (List.map_congr_left fun reg hreg => ?_)
  split
  · rename_i hs
    have hs' : reg.src = s := by simpa using hs
    rcases h reg hreg with h1 | h1
    · exact absurd hs' h1
    · refine congrArg List.sum (List.map_congr_left fun i hi => ?_)
      have hsome := h1 i (List.mem_range.mp hi)
      unfold wB24
      cases hv : vB24 t (pW24 Ti s (reg.base + i)) with
      | none => rw [hv] at hsome; cases hsome
      | some j => simp only [hv, Option.getD_some, Option.elim]
  · rfl

theorem regClaimBFF24_eq (Ti : TInst6) (s : YSrc)
    (h : ∀ t ∈ [0, 1], someB24 Ti s t && regAffB Ti s (wB24 Ti s t)) (ry2 : List FE2) (v : FE2) :
    regClaimBFF24 Ti s ry2 v = regClaimBF24 Ti s ry2 v := by
  unfold regClaimBFF24 regClaimBF24
  congr 1
  funext X
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  have h0 := h 0 (by simp)
  have h1 := h 1 (by simp)
  simp only [Bool.and_eq_true] at h0 h1
  dsimp only
  rw [regSumF_eq Ti s _ h0.2, regSum_someB24 Ti s 0 h0.1,
      regSumF_eq Ti s _ h1.2, regSum_someB24 Ti s 1 h1.1]

/-- **The deployed factored claims are the T24 claims** under the start-up check `regChkB24`. -/
theorem claimsBFF24_eq (Ti : TInst6) (h : regChkB24 Ti = true) (o : OutBF) :
    claimsBFF24 Ti o = claimsBF24 Ti o := by
  simp only [regChkB24, List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at h
  obtain ⟨hf, hs, hc, hk⟩ := h
  have e : ∀ s : YSrc, (∀ t ∈ [0, 1], (someB24 Ti s t && regAffB Ti s (wB24 Ti s t)) = true) →
      ∀ ry2 v, regClaimBFF24 Ti s ry2 v = regClaimBF24 Ti s ry2 v :=
    fun s hs ry2 v => regClaimBFF24_eq Ti s hs ry2 v
  simp only [claimsBFF24, claimsBF24, e .sflat (by simpa using hf), e .sigma (by simpa using hs),
    e .com (by simpa using hc), e .ks (by simpa using hk)]

/-- **The deployed typed-claim map decodes to shape B's stack claims at T24**, under `regChkB24`. -/
theorem tyFfastB24_dec (Ti : TInst6) (h : regChkB24 Ti = true) (x : Hdr) (o : OutBF) :
    (tyFfastB24 Ti x o).map FClaim.dec = claimsOnStackB24 Ti (outBD o) := by
  rw [tyFfastB24, claimsBFF24_eq Ti h o]
  exact claimsBF24_dec Ti o

end Lvm6.V.T24B
