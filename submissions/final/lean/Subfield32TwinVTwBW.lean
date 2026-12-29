import Lvm6VBRing
import Lvm6VPhiRK
import Lvm6VHdr
import Lvm6FSCert
import Lvm6VM2W

section BroadSubfield32TwinVTwO
set_option maxRecDepth 6000
set_option autoImplicit false
namespace Lvm6.Subfield32.Fast
open Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Subfield32.Whir (vanishingAt normVanishingAt basisVec novelAt bitsToNat)

/-! ## Fast `4 × 256` byte-LUT for `Subfield32.encode` on `u32` level-0 lanes (`laneF32`) -/

def encByte32 (k b : ℕ) : UInt64 :=
  (List.range 8).foldl (fun acc i =>
    if b.testBit i then acc ^^^ UInt64.ofNat (Lvm6.Subfield32.coordinates[8 * k + i]!) else acc) 0

def encTab32_0 : Array UInt64 := Array.ofFn (n := 256) fun b => encByte32 0 b.1
def encTab32_1 : Array UInt64 := Array.ofFn (n := 256) fun b => encByte32 1 b.1
def encTab32_2 : Array UInt64 := Array.ofFn (n := 256) fun b => encByte32 2 b.1
def encTab32_3 : Array UInt64 := Array.ofFn (n := 256) fun b => encByte32 3 b.1

@[inline] def enc32Fast (v : UInt64) : FK :=
  ⟨encTab32_0.getD (v &&& 0xFF).toNat 0 ^^^
   encTab32_1.getD ((v >>> 8) &&& 0xFF).toNat 0 ^^^
   encTab32_2.getD ((v >>> 16) &&& 0xFF).toNat 0 ^^^
   encTab32_3.getD ((v >>> 24) &&& 0xFF).toNat 0⟩

/-- Fast lane reader for `Subfield32.Deployed.laneVal`: level 0 (`z = true`) unpacks packed `u32` lane
`63 - s` from `32` `u64` words (`256 B` L0) via `enc32Fast`; levels `≥ 1` read `E2` pairs. -/
def laneF32 (z : Bool) (π : ByteArray) (r : RowsF) (oo : Option ℕ) (s : ℕ) : FE2 :=
  match oo with
  | none => 0
  | some o =>
    if z then
      let k := 63 - s
      let w := (rowWordF π r o (k / 2)).val
      let v := if k % 2 == 0 then w &&& 0xFFFFFFFF else w >>> 32
      FE2.ofK (enc32Fast v)
    else ⟨rowWordF π r o (2 * s), rowWordF π r o (2 * s + 1)⟩

end Lvm6.Subfield32.Fast
end BroadSubfield32TwinVTwO

section BroadPackedBundle0277

section ScopeSubfield32TwinVM2W

set_option maxRecDepth 6000
set_option autoImplicit false
namespace Lvm6.Subfield32.Fast
open Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ring
open Lvm.M3
open Lvm6.Ty (TInst6 TyInst6)

def valsMidFB32 (z : Bool) (κ ℓ h c t : ℕ) (rs : List RndF) (π : ByteArray) (hi qv : List FE2) (r : RowsF) :
    List FE2 :=
  List.ofFn fun k : Fin t => valAtFB κ ℓ rs hi (posNF h c qv k) (laneF32 z π r r.os[(k : ℕ)]?)

end Lvm6.Subfield32.Fast

end ScopeSubfield32TwinVM2W
end BroadPackedBundle0277

section BroadSubfield32TwinVTwBW
-- Shape B (`M = 22`, `CONV-CROWN-24`, zero SpongeTranspose): the computable twin of
-- `Lvm6.Subfield32.Deployed.whirPB` (`ladPS` over `ladB`: threshold fold & query groups,
-- two OOD points per mid level at grind 0, folds `[6, 4, 4]`, next widths `[32, 32]`,
-- final level with `260` scalars + bind `.B` + 8 tail sumcheck rounds).

/-!
# Fast twin: the shape-B opening (`CONV-CROWN-24`)

* `ladB_lit`; `padFB` (`Fin 22`), `padDB_map`.
* `TailOut2F`, `ood2Split_gv`, `fTail2`, `tw_tail2`.
* `glueF2`, `wGlueE2_eq`, `gluedCF2`, `gluedC2_eq`.
* `fMidWS`, `tw_midLWS`; `finRowsOKW`, `fFinBWS`, `tw_finB`, `tw_LB1`.
* **`fWhirPB`**, **`tw_whirPBw`**, **`tw_whirPB`**.
-/

set_option autoImplicit false

namespace Lvm6.Subfield32.Fast
open Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word

/-! ## A level's interface with two OOD points -/

/-- A level's interface output with two OOD points in the word field (`zv`: the pair group's `2(ko + 1)` values;
`qv`: the position group's `kq + 1` values; `lam`: post-opening batching challenge). -/
structure TailOut2F where
  hi : List FE2
  zv : List FE2
  y : FE2
  y' : FE2
  qv : List FE2
  lam : FE2
  cSum : FE2

/-- Query-value combination `λ Σ_{k<t} λ^(k+2) c_k` in `FE2`. -/
def cSumF2 (lam : FE2) (t : ℕ) (cs : List FE2) : FE2 :=
  lam * (psum lam (fun k => cs.getD k 0) t).1

/-- Fast `rowToE2` directly from a `RowsF` leaf offset in `π`. -/
def rowToFE2 (π : ByteArray) (r : RowsF) (o : ℕ) : List FE2 :=
  (List.range 16).map fun j => ⟨rowWordF π r o (2 * j), rowWordF π r o (2 * j + 1)⟩

/-- Fast `rowsToE2` directly from a `RowsF` record in `π`. -/
def rowsToFE2 (π : ByteArray) (r : RowsF) : List FE2 :=
  r.os.flatMap (rowToFE2 π r)

/-- Fast `tailP2 chalE2T` (`open-before-lam`): the high part, the next commitment, the bind, the pair group at
`TO` and both values, the position group at `TQ`, the openings, the `16 * t` raw-leaf binding reads checked
against `rowsToFE2`, a bind, and the post-opening `λ` group at `TLam`. -/
def fTail2 (nh ht wd i TO ko TQ kq t TLam : ℕ) (psF : List FE2 → List ℕ)
    (valsF : ByteArray → List FE2 → List FE2 → RowsF → List FE2) : VF TailOut2F :=
  VF.bind (fE2Reads nh) fun hi => VF.bind (fCommit ht wd) fun _ => VF.bind fSep fun _ =>
  VF.bind (fGrpT TO ((ko + 1) + ko)) fun zv => VF.bind fReadF fun y => VF.bind fReadF fun y' =>
  VF.bind (VF.bind (fGrpT TQ kq) fun qv =>
    VF.bind (fQuery i (psF qv)) fun r => fun π tr =>
      some ((qv, valsF π hi qv r, rowsToFE2 π r, r.os.length == t && (r.os.isEmpty || r.wd == 32)), tr)) fun qr =>
  VF.bind (fE2Reads (16 * t)) fun rb =>
  VF.guard (decide (rb = qr.2.2.1) && qr.2.2.2)
    (VF.bind fSep fun _ =>
     VF.bind (fGrpT TLam 0) fun lv =>
     let lam := lv.getD 0 0
     VF.pure ⟨hi, zv, y, y', qr.1, lam, cSumF2 lam t qr.2.1⟩)

/-- **The next level's claim with two OOD answers and committed query combination `cSum`**. -/
def gluedCF2 (σ y y' lam cSum : FE2) : FE2 :=
  σ + lam * y + lam * lam * y' + cSum

/-! ## The final level at thresholds -/

/-- Cube point `j` of length `τ` in `FE2` (bit `i` at index `i`). -/
def cubePtF (τ j : ℕ) : List FE2 := List.ofFn fun i : Fin τ => if j.testBit i.1 then 1 else 0

end Lvm6.Subfield32.Fast
end BroadSubfield32TwinVTwBW
