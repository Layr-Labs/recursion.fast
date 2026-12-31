-- New for every H(0) (Δ5 C4). The deployed H(0) layout `layQ6H`, decoded from the exporter's H(0) data
-- (`Lvm6DataLayH`), with the auxiliary blocks and constants by construction (`auxOf6H`, `cstOf6H`).
-- Additive: `Lvm6NodeLay` at H(0).
-- Δ6 swap: the leader modules named here as sources (`Lvm6NodeLay`) were removed in the swap.
import Lvm6LayP
import Lvm6NodeAux
import Lvm6NodeLayF
import Lvm6NodeLayFH
import Lvm6DataLayH

/-!
# The deployed H(0) layout (`layQ6H`)

* **`layP6H`**: the H(0) layout's parameters, decoded from `Lvm6.Data.layHexH` (the exporter's fixed point for
  `progQ6HF`, step 2b).
* **`layR6H`**: the layout without its auxiliary blocks; **`pS0H`**: `Q_sig`'s pointer on it (`pS0H_eq`);
  **`soR6H`**: `qsig6`'s outputs there.
* **`layQ6H`** `= layOfP p (auxOf6H soR6H (auxBaseOfP p)) cstOf6H` (built by the fast forms, `layQOfH_eq`).

Nothing is proved about `layQ6H`: every fact goes through the H(0) guard (`staticOk6HC`).
-/

set_option autoImplicit false

namespace Lvm6.Node.LayQ

open Lvm Lvm.Loop Lvm.Typed Lvm.QSig Lvm6.Node.Dep Lvm6.LayData
open Lvm6.Q (qsig6)

/-- **The deployed H(0) layout's parameters**, decoded. -/
def layP6H : Option LayP :=
  LayP.ofHex Lvm6.Data.layHexH

/-- The decoded H(0) layout without its auxiliary blocks. -/
def layR6H : Lay := match layP6H with
  | some p => layOfP p [] cstOf6H
  | none => default

/-- `Q_sig`'s pointer on the decoded H(0) layout (the guard's pointer cache, `nodeLayB3CH layR6H pS0H`). -/
def pS0H : Lvm.Loop.Build.Ptr := pSFH layR6H ⟨nK, 0⟩

theorem pS0H_eq : pS0H = pSH layR6H ⟨nK, 0⟩ := by
  rw [pS0H, pSFH_eq]

/-- `qsig6`'s outputs on the decoded H(0) layout (the `BITS` rows' cells). -/
def soR6H : SigOut × WalkC := (qsig6 sigI sigIl sbC pS0H).1

theorem soR6H_eq : soR6H = (qsig6 sigI sigIl sbC (pSH layR6H ⟨nK, 0⟩)).1 := by
  rw [soR6H, pS0H_eq]

/-- The deployed H(0) layout of decoded parameters, from `r` (meant: `layR6H`). -/
def layQOfH (r : Lay) : Option LayP → Lay
  | some p => { r with aux := auxOf6HF soR6H (auxBaseArr p.auxBase.toArray) }
  | none => default

/-- `layQOfH` at the layout without aux blocks is the reference construction. -/
theorem layQOfH_eq (o : Option LayP) : layQOfH (match o with | some p => layOfP p [] cstOf6H | none => default) o =
    match o with
    | some p => layOfP p (auxOf6H (qsig6 sigI sigIl sbC (pSH layR6H ⟨nK, 0⟩)).1 (auxBaseOfP p))
        [(zC, [0]), (qtC, Lvm6.Q.qltData6 (Lvm6.Q.planOfH Lvm6.P17H) lay6)]
    | none => default := by
  cases o with
  | none => rfl
  | some p =>
    simp only [layQOfH]
    rw [auxOf6HF_eq, soR6H_eq, cstOf6H_eq]
    rfl

/-- **The deployed H(0) layout**: decoded, the auxiliary blocks and the constants by construction. -/
def layQ6H : Lay := layQOfH layR6H layP6H

end Lvm6.Node.LayQ
