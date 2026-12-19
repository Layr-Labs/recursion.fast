-- New for every H(0) (Δ4): the schedule of the H(0) tree (DESIGN-H0-every §2.7, Revision 1), beside `sched6`.
import Lvm6FormatP17

/-!
# The H(0) schedule (`sched6H`)

Every ordinary tree layer (steps `1 … 23`) of the zero-midstate `16:1` packed RMFE tree ends its position stage in
six cubic rounds over `z`, three quadratic rounds over the slot bits of each row's 5-cycle cover, `m₀ m₁` and `β`
(`layerTapeH`), in place of the eleven cubic rounds, `t₀ t₁ t₂` and `β` of `layerTape`. Layer 0 (`layerTape`,
its last three position rounds vacuous in the program), the sponge, the typed phases and the opening are unchanged.
This is fs6's `reduction_core_tape` under `H0` (`crates/fs6/src/schedule.rs`).

`sched6H sh` is `sched6 sh` with `treePartH` for `treePart`; `toVH`, `qSOfH`, `bodyLenH`, `piLenOfH` are the
counts of `Lvm6Format` on it. `P17H` is `P17` with the H(0) counts (`qS = 3,294`, `|π| = 171,048`), each
kernel-checked against the schedule here. The leader's `sched6`, `P17` and their facts are not touched: the H(0)
program replaces them when its soundness is proved.
-/

set_option autoImplicit false

namespace Lvm6

namespace Shape

variable (sh : Shape)

/-- **One H(0) tree layer** (DESIGN-H0-every §2.7): product (`E 47`), `s` (`G 6`), `κ − 4` eq-mode rounds,
six cubic rounds over `z` (`R(3, 2)`), three quadratic slot rounds (`R(2, 2)`), `m₀ m₁` (`E 2`), `β` (`G 2`). -/
def layerTapeH (κ : ℕ) : List Item :=
  [.E sh.prodLen, .G sh.gr.layer] ++ rep (κ - 4) (rnd 2 sh.gr.eqR) ++
    rep 6 (rnd 3 sh.gr.posR) ++ rep 3 (rnd 2 sh.gr.posR) ++ [.E 2, .G sh.gr.beta]

/-- **The H(0) tree reduction** (`keccakCoreTape` with its layers `1 … layers − 1` as `layerTapeH`): lane point,
layer 0 (`layerTape`), the H(0) layers, the input opening, the 64 slices. -/
def keccakCoreTapeH (κ : ℕ) (top : Bool) : List Item :=
  [.G sh.gr.seg, .D 4] ++ sh.layerTape κ ++ rep (sh.layers - 1) (sh.layerTapeH κ) ++
    rep (if top then 8 else 7) (rnd 2 sh.gr.inR) ++ [.E 64]

/-- §6.2 with the H(0) tree reduction: `treePart` with `keccakCoreTapeH` for `keccakCoreTape` (a `treeTape`
shape, as `P17H`); a shape without the tree tape keeps `treePart`'s `keccakCore`. -/
def treePartH : List Item :=
  [.K 4, .G sh.gr.rho, .D (sh.logN - 1), .E 8, .G sh.gr.u, .E 21] ++
    if sh.treeTape then sh.keccakCoreTapeH sh.κ true else sh.keccakCore sh.κ true

end Shape

/-- **The H(0) schedule** of a shape: `sched6` with the H(0) tree part. -/
def sched6H (sh : Shape) : List Item :=
  sh.commitPart ++ sh.treePartH ++ sh.spongePart ++ sh.subT.typed ++ sh.subT.bus ++ sh.ringPart ++
    sh.openPart

/-- The H(0) number of queries (`qSOf` on `sched6H`). -/
def qSOfH (sh : Shape) : ℕ := 2 + V.queriesOf sh.levs (sched6H sh)

/-- The H(0) body length (`bodyLen` on `sched6H`). -/
def bodyLenH (sh : Shape) : ℕ := V.bytesOf sh.levs (sched6H sh)

/-- The H(0) proof length (`piLenOf` on `sched6H`). -/
def piLenOfH (sh : Shape) : ℕ := hdrLen sh + bodyLenH sh

/-- **The `VShape` the H(0) verifier walks**: `toV` with `sched6H`. -/
def toVH (sh : Shape) : V.VShape := ⟨2 ^ sh.logN, sh.phiVars, sh.levs, sched6H sh⟩

/-- **The H(0) shape**: `P17` with the H(0) counts, `qS = 3,294` (46 fewer: two ground groups in each of 23
layers) and `|π| = 171,048` (4,048 bytes fewer: ten scalars and two nonces in each of 23 layers). -/
def P17H : Shape := { P17 with qS := 3294, piLen := 171048 }

/-- **`qS` is the H(0) schedule's query count.** -/
theorem qS_P17H : qSOfH P17H = P17H.qS := by decide +kernel

/-- **`|π|` is the header and the H(0) schedule's bytes.** -/
theorem piLen_P17H : piLenOfH P17H = P17H.piLen := by decide +kernel

/-- The length rule holds for the H(0) schedule (`fsLenOK`), and every query is within the cap. -/
theorem fsLenOK_P17H : V.fsLenOK P17H.levs (sched6H P17H) = true := by decide +kernel

/-- `P17H`'s schedule is made of `P17`'s parts, the tree part the H(0) one (`P17H` differs from `P17` in the two
counts, which no part reads). -/
theorem P17H_eq : sched6H P17H = P17.commitPart ++ P17.treePartH ++ P17.spongePart ++ P17.subT.typed ++
    P17.subT.bus ++ P17.ringPart ++ P17.openPart := rfl

/-- `qS ≤ qV = 16384`. -/
theorem qS_le_qV_P17H : P17H.qS ≤ Params17.qV := by decide

end Lvm6
