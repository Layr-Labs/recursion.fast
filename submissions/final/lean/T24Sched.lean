/-
  R8: the T24 step-proof schedule, specified in the entry's own schedule language and counted by its own V1 counters
  (CryptoOps RECURSION R8, 2026-12-11). The depth-24 tree GKR is PR #44's idea; the shape is PR #46's `P17` (P17S).

  `sched6T24` is `sched6 P17` (`Lvm6Format.sched6`) with §6.2's Keccak core replaced by the T24 core:
    head      `G(3), D(4)`: the lane point `r_lane ∈ E^5`; no segment challenge, no `c_st`
    layers    24 × `layerT24 κ`: the parent's `layer` with `κ − 4` eq rounds (one segment; the parent's `κ − 3` count
              the segment bit)
    no middle-state opening (the parent's 6 slot rounds and `c_out`)
    input     11 rounds `R(2, ·)` (4 low bits, the top row bit, 6 slot bits), then the 64 slices
  and the level-0 leaf of the 18 occupied lanes (144 B; the parent's is 46 lanes, 368 B). Every other part (§6.1,
  §6.3–§6.6, grinds, WHIR levels 1–4) is `P17`'s by reference. The counts below come from `Lvm6.V.bytesOf`,
  `queriesOf`, `noncesOf`, `fsLens`, `fsLenOK` (`Lvm6VSched.lean`); they are compared in the R8 package with R4's
  Rust prototype (`fs6::schedule::tree_core_t24`, `kat::t24_counts`), an independent implementation.
-/
import Lvm6FormatP17
import Lvm6QLinkP17
import Lvm6QKWire
import Lvm6QLinkBridge

set_option autoImplicit false
open Lvm6

namespace R8T24

def layerT24 (sh : Shape) (κ : ℕ) : List Item :=
  [.E sh.prodLen, .G sh.gr.layer] ++ rep (κ - 4) (rnd 2 sh.gr.eqR) ++
    rep sh.posRounds (rnd 3 sh.gr.posR) ++ [.E 3, .G sh.gr.beta]

def coreT24 (sh : Shape) (κ : ℕ) : List Item :=
  [.G 3, .D 4] ++ rep 24 (layerT24 sh κ) ++ rep 11 (rnd 2 sh.gr.inR) ++ [.E 64]

def treePartT24 (sh : Shape) : List Item :=
  [.K 4, .G sh.gr.rho, .D (sh.logN - 1), .E 8, .G sh.gr.u, .E 21] ++ coreT24 sh sh.κ

def sched6T24 (sh : Shape) : List Item :=
  sh.commitPart ++ treePartT24 sh ++ sh.spongePart ++ sh.subT.typed ++ sh.subT.bus ++ sh.ringPart ++ sh.openPart

/-- P17S with 18 lanes and the 144-byte level-0 leaf (qS and |π| set to the values the counts must give). -/
def P17T24 : Shape :=
  { P17 with lanes := 18, levels := ⟨20, 7, 144, 117, 6, 10, 16, 14⟩ :: P17.levels.drop 1, qS := 4575, piLen := 244472 }

/-- The T24 child's plan (`Lvm6.Q.planOf` with `sched6T24`): `q₀`, the seed, then the walk of the items. -/
def itsT24 (sh : Shape) : List Lvm6.Q.It := (sched6T24 sh).flatMap (Lvm6.Q.itOfs (Lvm6.Q.lvOf sh))
def planT24 (sh : Shape) : List Lvm6.Q.PE6 :=
  ⟨.q0, 7⟩ :: ⟨.fs 0 0, seedLen sh⟩ :: (Lvm6.Q.walk (Lvm6.Q.lvOf sh) Lvm6.Q.w06 (itsT24 sh)).1
/-- The T24 child's openings (`opens6` on the T24 items). -/
def opensT24 (sh : Shape) : List Lvm6.Q.Open6Q := Lvm6.Q.opens6 (Lvm6.Q.lvOf sh) (itsT24 sh)

end R8T24

open R8T24 in
def main : IO Unit := do
  let p := P17
  let t := P17T24
  let L := p.levs
  let Lt := t.levs
  IO.println s!"grinds: rho {p.gr.rho} u {p.gr.u} seg {p.gr.seg} layer {p.gr.layer} eqR {p.gr.eqR} posR {p.gr.posR} beta {p.gr.beta} outR {p.gr.outR} inR {p.gr.inR}"
  IO.println s!"parent P17S tree part: bytes {V.bytesOf L p.treePart} queries {V.queriesOf L p.treePart} nonces {V.noncesOf p.treePart}"
  IO.println s!"T24 tree part:        bytes {V.bytesOf Lt (treePartT24 t)} queries {V.queriesOf Lt (treePartT24 t)} nonces {V.noncesOf (treePartT24 t)}"
  IO.println s!"T24 core only:        bytes {V.bytesOf Lt (coreT24 t t.κ)} queries {V.queriesOf Lt (coreT24 t t.κ)} nonces {V.noncesOf (coreT24 t t.κ)}"
  IO.println s!"parent P17S: qS {qSOf p} (field {p.qS}) |pi| {piLenOf p} (field {p.piLen}) body {bodyLen p} hdr {hdrLen p} fsLenOK {fsLenOK p} shapeOKS {shapeOKS p}"
  let qT := 2 + V.queriesOf Lt (sched6T24 t)
  let bT := V.bytesOf Lt (sched6T24 t)
  IO.println s!"T24:         qS {qT} |pi| {hdrLen t + bT} body {bT} hdr {hdrLen t} nonces {V.noncesOf (sched6T24 t)} fsLenOK {V.fsLenOK Lt (sched6T24 t)} shapeOKS {shapeOKS t} qS ≤ qV {decide (qT ≤ Params17.qV)} qS·3/2 ≤ qV {decide (qT * 3 / 2 ≤ Params17.qV)}"
  IO.println s!"T24 leaf bytes by level {Lt.map (·.lb)}; forbidden chain lengths: 64 and {Lt.map (·.lb) |>.eraseDups}"
  IO.println s!"T24 chain lengths: max {(V.fsLens Lt (sched6T24 t)).foldl max 0}; hits on 64/144/256: {((V.fsLens Lt (sched6T24 t)).filter fun n => n == 64 || n == 144 || n == 256).length}"
  -- the plan, the child's transcript rows, the openings (the entry's own format machinery)
  let pp := Lvm6.Q.planOf p
  let pt := planT24 t
  let hp := Lvm6.Q.hashedLen6 pp
  let ht := Lvm6.Q.hashedLen6 pt
  IO.println s!"parent plan: entries {pp.length} hashedLen6 {hp} B = nBlk {Lvm.KSponge.nBlk hp}; planOf rebuilt with sched6 = planOf: {decide ((⟨.q0, 7⟩ :: ⟨.fs 0 0, seedLen p⟩ :: (Lvm6.Q.walk (Lvm6.Q.lvOf p) Lvm6.Q.w06 (itsT24 p)).1) = pp)} (expected false: itsT24 uses the T24 tree part)"
  IO.println s!"T24 plan:    entries {pt.length} hashedLen6 {ht} B = nBlk {Lvm.KSponge.nBlk ht}; 17·B ≤ 2^17 {decide (17 * Lvm.KSponge.nBlk ht ≤ 2 ^ 17)}; streamOkL6 {Lvm6.Q.streamOkL6 pt}"
  let op := Lvm6.Q.opensP17
  let ot := opensT24 t
  IO.println s!"parent opens: {op.length}, opensOK {Lvm6.Q.opensOK pp op}; t per opening {op.map (·.t)}; total plan entries {(op.map fun o => o.t * (1 + o.path)).sum}"
  IO.println s!"T24 opens:    {ot.length}, opensOK {Lvm6.Q.opensOK pt ot}; t per opening {ot.map (·.t)}; total plan entries {(ot.map fun o => o.t * (1 + o.path)).sum}"
  IO.println s!"sched6 P17 = parent's parts with tree part swapped: {decide (sched6T24 p = sched6 p) } (expected false); sched6 P17 rebuilt from parts equals sched6: {decide (p.commitPart ++ p.treePart ++ p.spongePart ++ p.subT.typed ++ p.subT.bus ++ p.ringPart ++ p.openPart = sched6 p)}"
