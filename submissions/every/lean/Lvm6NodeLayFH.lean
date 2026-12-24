-- New for every H(0) (Δ5 C4). `nodeLayB3H`'s fast twin and the H(0) auxiliary blocks built directly
-- (`Lvm6NodeLayF` at H(0): `Q_sig`'s pointer by C3's `node6EHF`, the pointer cache, `auxOf6HF`). Additive.
import Lvm6NodeLayF
import Lvm6NodeAuxH
import Lvm6NodeBuildFH

/-!
# `nodeLayB3CH` (DESIGN-D5 §1.5)

The leader's fast forms, at H(0); each is proved equal to its reference form:
* **`qltCstBFH`** compares with `cstOf6H` (`qltCstBFH_eq`).
* **`pSFH`**: `Q_sig`'s pointer from C3's `FM` twin `node6EHF` (`pSFH_eq : pSFH lay p = pSH lay p`).
* **`pSH_congrY`**: `pSH lay p` depends on `lay.yregs` only; **`pSCH cl cp`** reads the pointer from a cache
  (`pSCH_eq` given `cp = pSH cl ⟨nK, 0⟩`).
* **`bitsAuxInBFH`**, **`bitsAuxInBCH`**: `bitsAuxInBH` with `pairsBF` (`bitsAuxInBFH_eq`, `bitsAuxInBCH_eq`).
* **`auxOf6HF`**: `auxOf6H` built directly (`auxOf6HF_eq`).
* **`nodeLayB3CH cl cp`**: `nodeLayB3H` by the fast forms with the pointer cache (`nodeLayB3CH_eq`).
-/

set_option autoImplicit false

namespace Lvm6.Node.Dep

open Lvm Lvm.Loop Lvm.Typed Lvm.BitsTab Lvm.Bits Lvm.QSig Lvm.Q2 Lvm.QTyped Lvm.Loop.Build
open Lvm6.Q (qsig6)
open Lvm6.Ty (TInst6)
open Lvm6.BF (FM St lift node6EHF rep_node6EH pushAll pushAll_p bind_def)

/-- **`qltCstBH` against `cstOf6H`** (the table built once, by `qltData6F`). -/
def qltCstBFH (lay : Lay) : Bool := decide (lay.cst = cstOf6H)

theorem qltCstBFH_eq (lay : Lay) : qltCstBFH lay = qltCstBH lay := by
  rw [qltCstBFH, qltCstBH, cstOf6H_eq]

/-- `node6EH`'s twin, then `Q_link` over the H(0) child, from the state at `p` (no blocks). -/
def preSFH (lay : Lay) : FM Unit :=
  node6EHF (tiOfH lay) (pubCOfH lay) ainC yInC ownC ownYC gateC >>= fun _ ↦ lift layerLinkH

/-- **`Q_sig`'s pointer in the H(0) circuit, fast**: the pointer of `preSFH`'s final state. -/
def pSFH (lay : Lay) (p : Ptr) : Ptr := (preSFH lay ⟨p, #[], []⟩).2.p

theorem pSFH_eq (lay : Lay) (p : Ptr) : pSFH lay p = pSH lay p := by
  have h1 : (node6EHF (tiOfH lay) (pubCOfH lay) ainC yInC ownC ownYC gateC ⟨p, #[], []⟩).2.p = pLH lay p := by
    rw [rep_node6EH, pushAll_p]
    rfl
  rw [pSFH, preSFH, bind_def, lift_snd_p, h1]
  rfl

theorem n6H_congrY {lay lay' : Lay} (h : lay.yregs = lay'.yregs) : n6H lay = n6H lay' := by
  have hb : Lvm6.QD.pubBase (tiOfH lay) = Lvm6.QD.pubBase (tiOfH lay') := by
    simp only [Lvm6.QD.pubBase, tiOfH, h]
  have hp : pubCOfH lay = pubCOfH lay' := by
    funext y
    unfold pubCOfH
    rw [hb]
  have ht : Lvm6.QD.ty6 (tiOfH lay) = Lvm6.QD.ty6 (tiOfH lay') := ty6_congrY h
  simp only [n6H, node6EH, ht, hp]

theorem pSH_congrY {lay lay' : Lay} (h : lay.yregs = lay'.yregs) (p : Ptr) : pSH lay p = pSH lay' p := by
  simp only [pSH, pLH, n6H_congrY h]

/-- **`pSH lay ⟨nK, 0⟩` with a cache**: a layout `cl` and its pointer `cp`, used when the regions agree. -/
def pSCH (cl : Lay) (cp : Ptr) (lay : Lay) : Ptr := if lay.yregs = cl.yregs then cp else pSFH lay ⟨nK, 0⟩

theorem pSCH_eq {cl : Lay} {cp : Ptr} (hc : cp = pSH cl ⟨nK, 0⟩) (lay : Lay) :
    pSCH cl cp lay = pSH lay ⟨nK, 0⟩ := by
  unfold pSCH
  split
  · rename_i h
    rw [hc, pSH_congrY h]
  · exact pSFH_eq lay _

/-- **`bitsAuxInBH`, fast**: the pointer by `pSFH`, the rows matched as generated. -/
def bitsAuxInBFH (lay : Lay) : Bool :=
  pairsBF (lay.aux.drop powAnsH.length) (bitsRowsSH (qsig6 sigI sigIl sbC (pSFH lay ⟨nK, 0⟩)).1)

theorem bitsAuxInBFH_eq (lay : Lay) : bitsAuxInBFH lay = bitsAuxInBH lay := by
  rw [bitsAuxInBFH, pSFH_eq, pairsBF_eq]
  rfl

/-- **`auxOf6H`, built directly** (`boolRowsF`/`outRowsL` per `BITS` row). -/
def auxOf6HF (so : SigOut × WalkC) (base : ℕ → ℕ) : List ABlk :=
  ((List.range powAnsH.length).map fun k ↦ powBlk (powAnsH.getD k (0, 0)).2 (base k) (powAnsH.getD k (0, 0)).1) ++
    ((bitsRowsSH so).zipIdx).flatMap fun (r, i) ↦
      [⟨0, boolRowsF (base (powAnsH.length + 2 * i))⟩, ⟨0, outRowsL r.1 (base (powAnsH.length + 2 * i)) r.2⟩]

theorem auxOf6HF_eq (so : SigOut × WalkC) (base : ℕ → ℕ) : auxOf6HF so base = auxOf6H so base := by
  simp only [auxOf6HF, auxOf6H, boolBlk6_eq, outBlk6_eq]

/-- **`bitsAuxInBH` with the pointer cache `(cl, cp)`.** -/
def bitsAuxInBCH (cl : Lay) (cp : Ptr) (lay : Lay) : Bool :=
  pairsBF (lay.aux.drop powAnsH.length) (bitsRowsSH (qsig6 sigI sigIl sbC (pSCH cl cp lay)).1)

theorem bitsAuxInBCH_eq {cl : Lay} {cp : Ptr} (hc : cp = pSH cl ⟨nK, 0⟩) (lay : Lay) :
    bitsAuxInBCH cl cp lay = bitsAuxInBH lay := by
  rw [bitsAuxInBCH, pSCH_eq hc, pairsBF_eq]
  rfl

/-- **`nodeLayB3H`, fast, with the pointer cache `(cl, cp)`** (the same conjuncts in the same order). -/
def nodeLayB3CH (cl : Lay) (cp : Ptr) (Ti : TInst6) : Bool :=
  powAuxInBH Ti.lay && qltCstBFH Ti.lay && pubCellsB Ti && noPubB Ti && bitsAuxInBCH cl cp Ti.lay && ccRegsRBH Ti

theorem nodeLayB3CH_eq {cl : Lay} {cp : Ptr} (hc : cp = pSH cl ⟨nK, 0⟩) (Ti : TInst6) :
    nodeLayB3CH cl cp Ti = nodeLayB3H Ti := by
  rw [nodeLayB3CH, nodeLayB3H, nodeLayBH, qltCstBFH_eq, bitsAuxInBCH_eq hc]

end Lvm6.Node.Dep
