-- New for every H(0) (Δ5 C4). The `KS` alias cells at H(0): `KSAlias` with the trace digest row `Bh − 1`, the
-- guard Bool on `ksPH` (`Lvm6NodeKS` over C3's `ksTH`/`ksPH`), its soundness, and its fast twin (`Lvm6GspKS`'s
-- arrays). Additive: no existing definition changes.
import Lvm6NodeKS
import Lvm6GspKS
import Lvm6NodeDeployH

/-!
# The `KS` alias cells at H(0) (DESIGN-D5 §1.5)

The H(0) node's sponge hashes `Bh = 2,967` blocks, so its trace digest is row `Bh − 1` (the leader's `3,020`).
`ksTH` is `ksT` with that `md` row; every other target, lane and cell is the leader's.
* **`KSAliasH`**: `KSAlias` with the `md` cells at row `Bh − 1`.
* **`ksTH_stack`**: `ksTH`'s targets are the stack's sponge columns (as `ksT_stack`).
* **`ksAliasHB Ti := ksAliasPB ksPH Ti`**, **`ksAliasHB_sound`**: `KSAliasH` on the stack's columns for every
  stack that is `C_main` on `ksPH`'s targets. **`KSAliasOkH`**, **`ksAliasChkH`**: the guard field.
* **`ksAliasHBF`**: the arrays twin (`ksAliasHBF_eq : ksAliasHBF Ti = (ksAliasChkH Ti).b`).
-/

set_option autoImplicit false

namespace Lvm6.Node.Dep

open Lvm Lvm.Loop Lvm.Typed LeanVM.Protocol LeanVM.Parameters
open Lvm6.Ty (TInst6)
open Lvm6.Ty.TInst6 (comCell)
open Lvm6.SP (xOf yOf)
open Lvm6.Node.Asm (cstOfA cstOfA_eq wordKO wordKO_eq)

/-- **The H(0) `KS` alias cells**: `KSAlias` with the `md` cells holding row `Bh − 1` (the H(0) trace digest). -/
structure KSAliasH (v : ℕ → FK) (X Yl : ℕ → ℕ → K) : Prop where
  xs : ∀ r < 912, ∀ l < 17, v (xsC + 17 * r + l) = FK.ofBF64 (X r l)
  ys : ∀ r < 449, ∀ l < 4, v (ysC + 4 * r + l) = FK.ofBF64 (Yl l (3072 + r))
  ysl : ∀ r < 400, ∀ l < 4, v (ysC + 4 * 2 ^ 10 + 4 * r + l) = FK.ofBF64 (Yl l (3584 + r))
  md : ∀ l < 4, v (mdC + l) = FK.ofBF64 (Yl l (Bh - 1))

/-- `ksTH`'s targets are the stack's sponge columns. -/
theorem ksTH_stack : StackOk ksTH := ⟨ksT_stack.x, ksT_stack.y⟩

/-- **The H(0) `KS` alias guard** (`ksAliasPB` on `ksPH`). -/
def ksAliasHB (Ti : TInst6) : Bool := ksAliasPB ksPH Ti

section
variable {Ti : TInst6} (L : Lvm.M3.Lay) (pw : ℕ → FK) (p : Column L.nuMain × Column L.nuRec)

/-- **`ksAliasHB` gives `KSAliasH`** on the stack's sponge columns, for every stack `q` that is `C_main` on
`ksPH`'s targets. -/
theorem ksAliasHB_sound (h : ksAliasHB Ti = true) (q : Stack)
    (hq : ∀ f ∈ ksPH.fams, ∀ r < f.rows, ∀ l < f.w, q (f.tgt r l) = comCell L p.1 p.2 false (f.tgt r l)) :
    KSAliasH (memTi Ti L pw p).k (xOf q) (yOf q) := by
  have hs := ksAliasPB_sound L pw p h
  have hS := ksTH_stack
  have mx : ksTH.xFam ksCD ∈ ksPH.fams := by simp [ksPH, Lvm6.KSP.KSTgt.params]
  have my : ksTH.yFam ksCD ∈ ksPH.fams := by simp [ksPH, Lvm6.KSP.KSTgt.params]
  have myl : ksTH.ylFam ksCD ∈ ksPH.fams := by simp [ksPH, Lvm6.KSP.KSTgt.params]
  have mm : ksTH.mdFam ksCD ∈ ksPH.fams := by simp [ksPH, Lvm6.KSP.KSTgt.params]
  refine ⟨fun r hr l hl ↦ ?_, fun r hr l hl ↦ ?_, fun r hr l hl ↦ ?_, fun l hl ↦ ?_⟩
  · have e := hs _ mx r hr l hl
    rw [← hq _ mx r hr l hl, Lvm6.KSP.KSTgt.xFam_tgt, ← hS.x q] at e
    exact e
  · have e := hs _ my r hr l hl
    rw [← hq _ my r hr l hl, Lvm6.KSP.KSTgt.yFam_tgt, ← hS.y q] at e
    exact e
  · have e := hs _ myl r hr l hl
    rw [← hq _ myl r hr l hl, Lvm6.KSP.KSTgt.ylFam_tgt, ← hS.y q] at e
    exact e
  · have e := hs _ mm 0 (by decide) l hl
    rw [← hq _ mm 0 (by decide) l hl, Lvm6.KSP.KSTgt.mdFam_tgt, ← hS.y q] at e
    exact e

end

/-- **The H(0) `KS` alias fact** of a typed instance (`KSAliasOk` at H(0)). -/
def KSAliasOkH (Ti : TInst6) : Prop :=
  ∀ (L : Lvm.M3.Lay) (pw : ℕ → FK) (p : Column L.nuMain × Column L.nuRec) (q : Stack),
    (∀ f ∈ ksPH.fams, ∀ r < f.rows, ∀ l < f.w, q (f.tgt r l) = comCell L p.1 p.2 false (f.tgt r l)) →
    KSAliasH (memTi Ti L pw p).k (xOf q) (yOf q)

/-- **`ksAliasHB` with its statement** (one `Chk`; the guard runs `.b`). -/
def ksAliasChkH (Ti : TInst6) : Chk (KSAliasOkH Ti) :=
  Chk.ofBool (ksAliasHB Ti) fun h L pw p q hq ↦ ksAliasHB_sound L pw p h q hq

/-- **`ksAliasHB`, the owners list and the constants as arrays** (`Lvm6.Gsp.ksAliasBH` at `ksPH`). -/
def ksAliasHBF (Ti : TInst6) : Bool :=
  Lvm6.Gsp.ksAliasPP ksPH Ti (cstOfA (Ti.lay.cst.map fun r ↦ (r.1, r.2.toArray)))
    (wordKO (Lvm.Typed.K.fl_ownL Ti.lay .K) Ti.lay)

theorem ksAliasHBF_eq (Ti : TInst6) : ksAliasHBF Ti = (ksAliasChkH Ti).b := by
  have e : (ksAliasChkH Ti).b = ksAliasPB ksPH Ti := by simp only [ksAliasChkH, ksAliasHB, Lvm6.Node.Chk.ofBool]
  rw [e, ← Lvm6.Gsp.ksAliasPP_orig, ksAliasHBF, cstOfA_eq, wordKO_eq]

end Lvm6.Node.Dep
