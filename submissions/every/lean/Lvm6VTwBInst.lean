-- New for H6 (shape B, helper L3): the deployed shape-B instance for `ProgB.progB` / `VSBc`: the doubled mini-bus
-- tables `tabsB` (the prover's `r3mb::tables_b`: the deployed P17 tables, every committed column relocated by the
-- view map `vB t`, C_rec columns at `recOff + off` first; copy B's separators `g^3 → g^5`, `g^4 → g^6`), the header
-- data (L1's `pwAOf`/`pwBOf`, `accFix`), the typed claims (`claimsOnStackB` and its twin `claimsBF`), and the
-- runner `VSBdep` at the deployed base `base6`.
import Lvm6VTwBF
import Lvm6VTwBTabs
import Lvm6VTwBClaims
import Lvm6PhBProg
import Lvm6VGuard6
import Lvm6VPhiPT
import Lvm6PhBTabRead

/-!
# The deployed shape-B instance and runner

* `sepB`, `relocColB`, **`relocTabB t tb`**, **`tabsB`** (copy A's relocated tables, then copy B's).
* **`iBdep x`** = `⟨base6.Ti, pwAOf, pwBOf, tabsB, accFix x⟩`, `tyCdep`, `tyFdep`, `tyFdep_dec`.
* **`VSBdep := VSBc (guard6 && PhBTab.capInB) iBdep base6.P.eval8 tyFdep`** (computable; L1d's `capInB`: the
  read tables' columns lie in `com`), `VSBdepSpec`.
-/

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm Lvm.E2V Lvm.M3

/-- **The deployed shape-B instance** of a header. -/
def iBdep (x : Hdr) : ProgB.InstB :=
  ⟨base6.Ti, PhB.pwAOf base6.Ti x, PhB.pwBOf base6.Ti x, tabsB, accFix x⟩

/-- The typed stack claims (`claimsOnStackB`, SPEC-B §4 rows 32–39). -/
noncomputable def tyCdep (_x : Hdr) (o : PhB.OutB) : List StackClaim6 := PhB.claimsOnStackB base6.Ti o

/-- Their twin. -/
def tyFdep (_x : Hdr) (o : OutBF) : List FClaim := claimsBF base6.Ti o

theorem tyFdep_dec (x : Hdr) (o : OutBF) : (tyFdep x o).map FClaim.dec = tyCdep x (outBD o) :=
  claimsBF_dec _ _

/-- **The guard gives the instance facts** at every header. -/
theorem instOkB_dep (h : guard6 = true) (x : Hdr) : InstOkB (iBdep x) base6.P.eval8 :=
  ⟨⟨(staticOk6_ok h).lay, (staticOk6_ok h).one⟩, (staticOk6_ok h).tyLay, (staticOk6_ok h).tyLay.1,
    fun pt => (PT.eval8_eq _ pt).trans (phiChk_ok (staticOk6_ok h).lay (staticOk6_ok h).phi pt)⟩

/-- **The deployed computable shape-B runner.** -/
def VSBdep : Lvm.T.SProg := VSBc (guard6 && PhBTab.capInB) iBdep base6.P.eval8 tyFdep

/-- The specified shape-B runner it equals (`VSBc_eq`, given the guard's facts). -/
noncomputable def VSBdepSpec : Lvm.T.SProg := VSBspec (guard6 && PhBTab.capInB) iBdep tyCdep

/-- **`VSBdep` is the specified runner**, given the multiaffinity `MAOKB` (L1's soundness side). -/
theorem VSBdep_eq (hMA : MAOKB iBdep tyCdep) : VSBdep = VSBdepSpec :=
  VSBc_eq _ iBdep tyCdep base6.P.eval8 tyFdep fun h => by
    simp only [Bool.and_eq_true] at h
    exact ⟨hMA, instOkB_dep h.1, tyFdep_dec⟩

end Lvm6.V
