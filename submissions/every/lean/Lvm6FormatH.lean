-- Wave 1A (RideH1 + FROB6 + P17 WHIR): the unified ridden H(0) schedule (`sched6H := RideH1.schedH1`).
import Lvm6FormatP17
import Lvm6RideH1Sched

/-!
# The Wave 1A schedule (`sched6H`)

`sched6H sh` is `Lvm6.RideH1.schedH1 sh`:
`sh.commitPart ++ midItemsH1 ++ [.B, .G sh.gRing] ++ sh.openPart`,
where `midItemsH1 = preFrobItems ++ frobEndItems` rides sponge, link, and typed sumchecks
1-rider-per-round inside the 24 unpacked H(0) tree layers and merges tree + sponge bit-claims via `FROB6`.
-/

set_option autoImplicit false

namespace Lvm6

namespace Shape

variable (sh : Shape)

/-- One unpacked H(0) tree layer (kept for `Lvm6QKLayH` / `Lvm6QKLaneG` helpers). -/
def layerNoRmfeH (κ : ℕ) : List Item :=
  rep κ (rnd 2 sh.gr.eqR) ++ rep 6 (rnd 3 sh.gr.posR) ++ rep 3 (rnd 2 sh.gr.posR) ++ [.E 2, .G sh.gr.beta]

/-- The unpacked H(0) tree reduction (kept for `Lvm6QKLaneG` helpers). -/
def keccakCoreNoRmfeH (κ : ℕ) (top : Bool) : List Item :=
  [.G sh.gr.seg, .D 4] ++ sh.layerNoRmfe κ ++ rep (sh.layers - 1) (sh.layerNoRmfeH κ) ++
    rep (if top then 4 else 3) (rnd 2 sh.gr.inR) ++ [.E 64]

/-- §6.2 with the unpacked H(0) tree reduction (kept for legacy tree-part helpers). -/
def treePartH : List Item :=
  [.K 4, .G sh.gr.rho, .D (sh.logN - 1), .E 8, .G sh.gr.u, .E 21] ++
    if sh.treeNoRmfe then sh.keccakCoreNoRmfeH sh.κ true else sh.keccakCore sh.κ true

end Shape

/-- **The Wave 1A schedule** of a shape: `commitPart ++ midItemsH1 ++ [.B, .G sh.gRing] ++ openPart`. -/
def sched6H (sh : Shape) : List Item := Lvm6.RideH1.schedH1 sh

/-- The Wave 1A number of queries (`qSOf` on `sched6H`). -/
def qSOfH (sh : Shape) : ℕ := 2 + V.queriesOf sh.levs (sched6H sh)

/-- The Wave 1A body length (`bodyLen` on `sched6H`). -/
def bodyLenH (sh : Shape) : ℕ := V.bytesOf sh.levs (sched6H sh)

/-- The Wave 1A proof length (`piLenOf` on `sched6H`). -/
def piLenOfH (sh : Shape) : ℕ := hdrLen sh + bodyLenH sh

/-- **The `VShape` the Wave 1A verifier walks**: `toV` with `sched6H`. -/
def toVH (sh : Shape) : V.VShape := ⟨2 ^ sh.logN, sh.phiVars, sh.levs, sched6H sh⟩

/-- **The Wave 1A shape**: `P17` with the Wave 1A counts (`qS = 2,413`, `|π| = 103,928`). -/
def P17H : Shape := { P17 with qS := 2413, piLen := 103928 }

/-- **`qS` is the Wave 1A schedule query count.** -/
theorem qS_P17H : qSOfH P17H = P17H.qS := by decide +kernel

/-- **`|π|` is the header and the Wave 1A schedule bytes.** -/
theorem piLen_P17H : piLenOfH P17H = P17H.piLen := by decide +kernel

/-- The length rule holds for the Wave 1A schedule (`fsLenOK`), and every query is within the cap. -/
theorem fsLenOK_P17H : V.fsLenOK P17H.levs (sched6H P17H) = true := by decide +kernel

/-- `P17H` schedule split. -/
theorem P17H_eq : sched6H P17H = P17.commitPart ++ Lvm6.RideH1.midItemsH1 ++ [.B, .G P17.gRing] ++ P17.openPart := rfl

/-- `qS ≤ qV = 16384`. -/
theorem qS_le_qV_P17H : P17H.qS ≤ Params17.qV := by decide

end Lvm6
