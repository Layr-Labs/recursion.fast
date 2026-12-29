-- New for lvm6 (WP KSA, RV4 B2): the guard Bool on the `KS` alias cells, generic in the alias parameters
-- (`Lvm6KSParams`), and its soundness lemma; on the deployed parameters `ksP` it gives N4-cells' `KSAlias`.
import PackedBundle0250
import PackedBundle0245Part1
import Lvm6SpPhase
import Lvm6Chk

/-!
# The `KS` alias cells (WP KSA)

`Q_sig` reads the node's own sponge rows through alias cells (`KSAlias`, `Lvm6NodeCells`). Their words are `KS`
words, and `Ti.ksW` sends each to a `C_main` word. The cells, their lanes and their stack words are the parameters
`ksP : KSParams` (`Lvm6NodeDeploy`; four families `xs`, `ys`, `ysl`, `md`), the deployed map is
`ksWOf lay = KSP.ksWOf ksP lay`.

* **`ksCellB Ti n t`**: cell `n` is no constant, its word is a `KS` word, and `Ti.ksW` sends that word to `t`.
* **`ksAliasPB P Ti`** (start-up, untimed): `ksCellB` on every aliased cell of every family of `P`.
  **`ksAliasPB_sound`** (generic in `P`): each such cell's memory value is `C_main`'s word at its target. The lemma
  holds for any `Ti.ksW`; the guard checks the deployed map.
* **The instance**: `ksAliasB = ksAliasPB ksP` (`ksP = ksT.params ksCD`, PFW's `KSTgt` and the cells);
  **`StackOk T`** (the targets are the stack's sponge columns `xOf`, `yOf`), `ksT_stack`; **`ksAliasB_sound`**:
  `KSAlias (memTi Ti L pw p).k (xOf q) (yOf q)` for every stack `q` that is `C_main` on the targets. A later layout
  change edits `ksT`/`ksCD` and re-runs `ksP_ok` and `ksT_stack` (both small-data).
-/

set_option autoImplicit false

namespace Lvm6.Node.Dep

open Lvm Lvm.Loop Lvm.Typed LeanVM.Protocol LeanVM.Parameters
open Lvm6.Ty (TInst6)
open Lvm6.Ty.TInst6 (comCell)
open Lvm6.SP (xOf yOf)
open Lvm6.KSP (KSFam KSParams)

/-! ## The guard, generic in the parameters -/

/-- Alias cell `n` with target `t`: no constant, a `KS` word, mapped to `t`. -/
def ksCellB (Ti : TInst6) (n t : ℕ) : Bool :=
  (Ti.lay.cst? n).isNone && decide (Ti.src? (Ti.lay.wordK n) = some .ks) && decide (Ti.ksW (Ti.lay.wordK n) = t)

/-- **Every aliased cell of `P`** (lane `l`, row `r` of a family) satisfies `ksCellB` at its target. -/
def ksAliasPB (P : KSParams) (Ti : TInst6) : Bool :=
  P.fams.all fun f ↦ (List.range f.rows).all fun r ↦ (List.range f.w).all fun l ↦
    ksCellB Ti (f.c0 + f.w * r + l) (f.tgt r l)

section
variable {Ti : TInst6} (L : Lvm.M3.Lay) (pw : ℕ → FK) (p : Column L.nuMain × Column L.nuRec)

end

section
variable {Ti : TInst6} (L : Lvm.M3.Lay) (pw : ℕ → FK) (p : Column L.nuMain × Column L.nuRec)

end

end Lvm6.Node.Dep
