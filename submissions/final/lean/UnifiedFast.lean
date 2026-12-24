import SparsePack000
import SparsePack005
import Lvm6Inner4Node

namespace Packed674.Unified
open RecursionFast Lvm6 Lvm6.Inner4Ary Lvm6.Inner4Ary.Phases Lvm6.Inner4Ary.Asm
open Lvm6.V
open Lvm (FE2)
open Lvm6.Inner4Ary.Whir4Ext (fTree4Leaf fSponge4Pure fTyped4Pure glueF2 fFin4 ofVF)
set_option autoImplicit false

def commitF : VF (List FClaim) :=
  VF.bind (fCommit 22 194) fun _ =>
  VF.bind (fDraws 44) fun zv =>
  VF.bind fReadF fun y1 =>
  VF.bind fReadF fun y2 =>
  VF.pure [pcF (zv.take 22, y1), pcF (zv.drop 22, y2)]

def sliceF (b : Bool) (s : SliceF) : SliceF :=
  ⟨s.pt ++ [if b then 1 else 0], s.s⟩

def extendF (b : Bool) (c : FClaim) : FClaim :=
  ⟨fun p => c.f (p.take 21) * eqPtF [if b then 1 else 0] (p.drop 21), c.v⟩

theorem sliceF_dec (b : Bool) (s : SliceF) :
    (sliceF b s).dec = extendSlice b s.dec := by
  cases b <;> simp [sliceF, SliceF.dec, extendSlice, bit]

theorem extendF_dec (b : Bool) (c : FClaim) :
    (extendF b c).dec = extendClaim 21 b c.dec := by
  refine Prod.ext ?_ rfl
  funext x
  cases b <;> simp [extendF, FClaim.dec, extendClaim, bit, toE2_eqPtF,
    ← List.map_take, ← List.map_drop, Function.comp_def, FE2.toE2_ofE2]

def batchFJoint (sl : List SliceF) (st : List FClaim) : VF FClaim :=
  VF.bind fSep fun _ =>
  VF.bind fRead fun _ =>
  VF.bind (fSamples 33) fun answers =>
  VF.guard (powHead 17 answers) (VF.pure (claimOf6F sl st (ringOut6F answers)))

/-- Combined row order is the reverse of logical active slots. -/
@[inline] def laneFJoint (π : ByteArray) (r : RowsF) (oo : Option ℕ) (s : ℕ) : FE2 :=
  match oo with
  | none => 0
  | some o =>
    if s < 128 then
      if s < 98 then FE2.ofK (rowWordF π r o (193 - s)) else 0
    else
      match leaf4LaneIdx (s - 128) with
      | some k => FE2.ofK (rowWordF π r o (95 - k))
      | none => 0

def padF22 (y : List FE2) : List FE2 := List.ofFn fun i : Fin 22 => y.getD i 0

def openingF (cl : FClaim) : VF Bool :=
  let φ0 : List FE2 → FE2 := fun y => cl.f ((padF22 y).drop 8 ++ (padF22 y).take 8)
  Lvm6.V.VF.bind (fRounds 16 8) fun rs =>
  Lvm6.V.VF.bind (fE2Reads 8) fun hi =>
  Lvm6.V.VF.bind fSep fun _ =>
  Lvm6.V.VF.bind (fCommit 20 64) fun _ =>
  Lvm6.V.VF.bind (fDraws 28) fun zv =>
  Lvm6.V.VF.bind fReadF fun y =>
  Lvm6.V.VF.bind fReadF fun y' =>
  Lvm6.V.VF.bind (fGrp 21 5) fun qv =>
  Lvm6.V.VF.bind (fGrp 16 0) fun lv =>
  Lvm6.V.VF.bind (fQuery 0 (posListF 22 5 27 qv)) fun r => fun π tr =>
    let lam := lv.getD 0 0
    let cSum := lam * (psum lam (fun k => valAtF 14 8 rs hi (posNF 22 5 qv k) (laneFJoint π r r.os[k]?)) 27).1
    let σ1 := foldsCF 8 rs cl.v + lam * y + lam * lam * y' + cSum
    let φ1 := glueF2 (fun z => φ0 (alphasF 8 rs ++ z)) (zv.take 14) (zv.drop 14) lam (posNF 22 5 qv)
    fFin4 φ1 σ1 π tr

def programF (x y : Hdr4) : VF Bool :=
  VF.bind commitF fun c0 =>
  VF.bind (fTree4Leaf y) fun t =>
  VF.bind (fSponge4Pure true) fun s =>
  VF.bind (fTyped4Pure true x) fun ty =>
  VF.bind (batchFJoint [sliceF true t.1, sliceF false s.1]
    (c0 ++ t.2.map (extendF true) ++ (s.2 ++ ty).map (extendF false))) openingF

/-- The arithmetic refinement and child acceptance proofs require both
    static checks even when the unified argument is verified on its own. -/
def decision (h : Header) (events : List NV4) : Bool :=
  runVF4 (ofVF (programF (nodeHeader h) (treeHeader h))) h.wire events &&
    guardInner4All && Lvm6.Inner4Ary.Node.ksRegAffInner4B

theorem decision_checks {h : Header} {events : List NV4} (ok : decision h events = true) :
    runVF4 (ofVF (programF (nodeHeader h) (treeHeader h))) h.wire events = true ∧
    guardInner4All = true ∧ Lvm6.Inner4Ary.Node.ksRegAffInner4B = true := by
  simpa only [decision,Bool.and_eq_true,and_assoc] using ok

def verifier := verify (replay decision)

theorem queries (vk c : Digest) (π : Proof) (H : ByteArray → Digest) :
    ((verifier vk c π).queries H).length ≤ 1585 :=
  verify_queries decision vk c π H

theorem same_replay (π : Proof) (h : Header) (read : parse π = some h) :
    verifier h.vk h.A π = verifier h.vk h.B π :=
  (same_program (replay decision) π h read).1.trans (same_program (replay decision) π h read).2.symm

end Packed674.Unified
