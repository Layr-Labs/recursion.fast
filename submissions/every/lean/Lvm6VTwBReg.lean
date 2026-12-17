-- New for H6 (shape B, helper L3): shape B's region claims in factored form (as P17's `regClaimFF`, `Lvm6VPhiReg`):
-- copy `t`'s word map `y ↦ vB t (pW s y)` is a shift on every region (start-up check `regAffB`) and defined there
-- (`someB`), so each copy's region weight is `eq(r_hi)·eq(X_hi)·wPre` (about `3l` products) instead of a sum over
-- `2^l` words.
import Lvm6VTwBMA
import Lvm6VPhiReg

/-!
# Factored region claims at shape B

* `wB Ti s t`, `someB Ti s t`, `regChkB Ti` (the start-up checks of the three sources at both copies).
* `regClaimBFF`, **`regClaimBFF_eq`** (`= regClaimBF` under the checks), `claimsBFF`, **`claimsBFF_eq`**.
* **`VSBfast := VSBc (guard6 && PhBTab.capInB && regChkB base6.Ti) iBdep base6.P.eval8 tyFfast`**, **`VSBfast_eq : VSBfast =
  VSBspec (guard6 && PhBTab.capInB && regChkB base6.Ti) iBdep tyCdep`**.
-/

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V Lvm.Typed Lvm.Loop
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ty (TInst6 regSumW)
open Finset

/-- Copy `t`'s B-stack word of region word `y` of source `s` (`0` off the view). -/
def wB (Ti : TInst6) (s : YSrc) (t y : ℕ) : ℕ := (NodeB.vB t (PhB.pW Ti s y)).getD 0

/-- **Start-up check**: copy `t`'s word map is defined on every region word of source `s`. -/
def someB (Ti : TInst6) (s : YSrc) (t : ℕ) : Bool :=
  Ti.lay.yregs.all fun reg => reg.src != s ||
    (List.range (2 ^ reg.log)).all fun i => (NodeB.vB t (PhB.pW Ti s (reg.base + i))).isSome

/-- **The start-up checks** of shape B's region claims (three sources, two copies). -/
def regChkB (Ti : TInst6) : Bool :=
  [YSrc.sigma, YSrc.com, YSrc.ks].all fun s => [0, 1].all fun t => someB Ti s t && regAffB Ti s (wB Ti s t)

/-- **A shape-B region claim, factored.** -/
def regClaimBFF (Ti : TInst6) (s : YSrc) (ry2 : List FE2) (v : FE2) : FClaim :=
  ⟨fun X => ∑ t ∈ range 2, eqAtF [ry2.getD yVars 0] t * regSumF Ti s (wB Ti s t) (ry2.take yVars) X, v⟩

theorem regSum_someB (Ti : TInst6) (s : YSrc) (t : ℕ) (h : someB Ti s t = true) (r X : List FE2) :
    regSumW Ti (· == s) (fun y => eqAtF r y * eqAtF X (wB Ti s t y)) =
      regSumW Ti (· == s) (fun y => eqAtF r y * (NodeB.vB t (PhB.pW Ti s y)).elim 0 fun i => eqAtF X i) := by
  unfold regSumW
  simp only [someB, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, List.mem_range] at h
  refine congrArg List.sum (List.map_congr_left fun reg hreg => ?_)
  split
  · rename_i hs
    have hs' : reg.src = s := by simpa using hs
    rcases h reg hreg with h1 | h1
    · exact absurd hs' h1
    · refine congrArg List.sum (List.map_congr_left fun i hi => ?_)
      have hsome := h1 i (List.mem_range.mp hi)
      unfold wB
      cases hv : NodeB.vB t (PhB.pW Ti s (reg.base + i)) with
      | none => rw [hv] at hsome; cases hsome
      | some j => simp only [hv, Option.getD_some, Option.elim]
  · rfl

theorem regClaimBFF_eq (Ti : TInst6) (s : YSrc) (h : ∀ t ∈ [0, 1], someB Ti s t && regAffB Ti s (wB Ti s t))
    (ry2 : List FE2) (v : FE2) : regClaimBFF Ti s ry2 v = regClaimBF Ti s ry2 v := by
  unfold regClaimBFF regClaimBF
  congr 1
  funext X
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht' : t ∈ [0, 1] := by
    have := Finset.mem_range.mp ht
    interval_cases t <;> simp
  have h' := h t ht'
  simp only [Bool.and_eq_true] at h'
  rw [regSumF_eq Ti s _ h'.2, regSum_someB Ti s t h'.1]

/-- Shape B's typed claims with the factored region claims. -/
def claimsBFF (Ti : TInst6) (o : OutBF) : List FClaim :=
  [recClaimBF 0 o.r.1 (o.r.2.getD 0 0), recClaimBF 1 o.r.1 (o.r.2.getD 1 0),
    regClaimBFF Ti .sigma o.ry2 (o.rv.getD 2 0), regClaimBFF Ti .com o.ry2 (o.rv.getD 0 0),
    regClaimBFF Ti .ks o.ry2 (o.rv.getD 3 0)] ++ o.cl

theorem claimsBFF_eq (Ti : TInst6) (h : regChkB Ti = true) (o : OutBF) : claimsBFF Ti o = claimsBF Ti o := by
  simp only [regChkB, List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at h
  obtain ⟨hs, hc, hk⟩ := h
  have e : ∀ s : YSrc, (∀ t ∈ [0, 1], (someB Ti s t && regAffB Ti s (wB Ti s t)) = true) →
      ∀ ry2 v, regClaimBFF Ti s ry2 v = regClaimBF Ti s ry2 v := fun s hs ry2 v => regClaimBFF_eq Ti s hs ry2 v
  simp only [claimsBFF, claimsBF,
    e .sigma (by simpa using hs), e .com (by simpa using hc), e .ks (by simpa using hk)]

/-- The fast typed claims at the deployed base. -/
def tyFfast (_x : Hdr) (o : OutBF) : List FClaim := claimsBFF base6.Ti o

/-- **The deployed computable shape-B runner with factored region claims.** -/
def VSBfast : Lvm.T.SProg := VSBc (guard6 && PhBTab.capInB && regChkB base6.Ti) iBdep base6.P.eval8 tyFfast

/-- **`VSBfast` is the specified runner** at the flag `guard6 && regChkB base6.Ti`. -/
theorem VSBfast_eq : VSBfast = VSBspec (guard6 && PhBTab.capInB && regChkB base6.Ti) iBdep tyCdep :=
  VSBc_eq _ _ _ _ _ fun h => by
    simp only [Bool.and_eq_true] at h
    exact ⟨maokB iBdep, instOkB_dep h.1.1, fun x o => by rw [tyFfast, claimsBFF_eq _ h.2]; exact tyFdep_dec x o⟩

end Lvm6.V
