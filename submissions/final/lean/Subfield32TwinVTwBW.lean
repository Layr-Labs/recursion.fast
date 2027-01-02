import Lvm6KMultiTwB
import Lvm6VPhiRK
import Lvm6VHdr
import Lvm6FSCert
import Lvm6XBHist
import Lvm6VTwBReg
import Lvm6XFillG
import CombinedFollow
import Lvm6PhBTyCheck
section
section BroadSubfield32TwinVTwO
set_option maxRecDepth 6000
set_option autoImplicit false
namespace Lvm6.Subfield32.Fast
open Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Subfield32.Whir (vanishingAt normVanishingAt basisVec novelAt bitsToNat)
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
set_option autoImplicit false
namespace Lvm6.Subfield32.Fast
open Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
structure TailOut2F where
  hi : List FE2
  zv : List FE2
  y : FE2
  y' : FE2
  qv : List FE2
  lam : FE2
  cSum : FE2
def cSumF2 (lam : FE2) (t : ℕ) (cs : List FE2) : FE2 :=
  lam * (psum lam (fun k => cs.getD k 0) t).1
def rowToFE2 (π : ByteArray) (r : RowsF) (o : ℕ) : List FE2 :=
  (List.range 16).map fun j => ⟨rowWordF π r o (2 * j), rowWordF π r o (2 * j + 1)⟩
def rowsToFE2 (π : ByteArray) (r : RowsF) : List FE2 :=
  r.os.flatMap (rowToFE2 π r)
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
def gluedCF2 (σ y y' lam cSum : FE2) : FE2 :=
  σ + lam * y + lam * lam * y' + cSum
def cubePtF (τ j : ℕ) : List FE2 := List.ofFn fun i : Fin τ => if j.testBit i.1 then 1 else 0
end Lvm6.Subfield32.Fast
end BroadSubfield32TwinVTwBW
end
section
section BroadPackedBundle0286
section ScopeSubfield32TwinVTwBF
set_option autoImplicit false
namespace Lvm6.Subfield32.Fast
open Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ty (TInst6 phiVarsE)
open Lvm6.QD (TyLayOk StreamRegs6)
def hdrBytesB (π : ByteArray) : List UInt8 := bl (π.extract 0 (Lvm6.V.hdrLen (toVB P17B)))
theorem hdrBytesB_eq (π : ByteArray) : hdrBytesB π = (bl π).take (Lvm6.V.hdrLen (toVB P17B)) := by
  rw [hdrBytesB, bl_extract, List.drop_zero, Nat.sub_zero]
end Lvm6.Subfield32.Fast
end ScopeSubfield32TwinVTwBF
end BroadPackedBundle0286
section BroadLvm6XBFill
set_option autoImplicit false
namespace Lvm6.XB
open RecursionFast Lvm Lvm.X Lvm.FS Lvm6.Whir
open LeanVM.Protocol.Compile (Ev VerifierProgram commits)
open LeanVM.Parameters (E E2 e2OfE)
open Lvm6.X
def tailOps2B (nh ht wd ko kq i nBind : ℕ) : List Op :=
  (@List.append Op (List.replicate nh .rd)
    (@List.append Op ([.cap ht wd])
    (@List.append Op ([.smp])
    (@List.append Op ((.rd :: List.replicate ((ko + 1) + ko + 1) .smp))
    (@List.append Op ([.rd])
    (@List.append Op ([.rd])
    (@List.append Op (@List.append Op ((.rd :: List.replicate (kq + 1) .smp))
    (@List.append Op ([.opn i])
    ([])))
    (@List.append Op (List.replicate nBind .rd)
    (@List.append Op ([])
    (@List.append Op ([.smp])
    (@List.append Op ((.rd :: List.replicate (0 + 1) .smp))
    ([]))))))))))))
def tailsB : ℕ → List Op
  | 0 => tailOps2B 6 24 32 14 4 0 352
  | _ => tailOps2B 4 24 32 10 3 1 272
def opsB : List Op :=
  (@List.append Op ((List.replicate 6 roundOps).flatten)
    (@List.append Op (tailsB 0)
    (@List.append Op ((List.replicate 4 roundOps).flatten)
    (@List.append Op (tailsB 1)
    (@List.append Op ((List.replicate 4 roundOps).flatten)
    (@List.append Op (List.replicate (2 ^ 7 + 4) .rd)
    (@List.append Op ([.smp])
    (@List.append Op ((.rd :: List.replicate (2 + 1) .smp))
    ([.opn 2])))))))))
def tlDB (i : ℕ) : ℕ := (tailsB i).length
def baseDB : ℕ → ℕ
  | 0 => 0
  | i + 1 => baseDB i + 7 * rndB i + tlDB i
def NDB : ℕ := 699
def reqsB : List (ℕ × ℕ) :=
  ((List.range 3).flatMap fun i ↦ (List.range (rndB i)).flatMap fun k ↦
    [(NDB + baseDB i + 7 * k + 5, FDep.ch i k), (NDB + baseDB i + 7 * k + 6, FDep.ch i k + 2)]) ++
  ((List.range 2).flatMap fun i ↦ (List.range (rndB i)).map fun k ↦
    (NDB + baseDB i + 7 * rndB i + k, FDep.hi i + 2 * k)) ++
  ((List.range 132).map fun k ↦ (NDB + baseDB 2 + 7 * 4 + k, FDep.s + 2 * k))
def fillTabB : List (Bool × ℕ × ℕ) := reqsB.flatMap fun r ↦ cpOf (srcsB.getD r.1 default) r.2
def reqOKB (r : ℕ × ℕ) : Bool :=
  match srcsB.getD r.1 default with
  | .smp p => decide (p < nChB)
  | .rd off w => decide (w = 16) && decide (off % 8 = 0) && decide (off + 16 ≤ pzB)
  | _ => false
theorem fillTab_factsB : fillTabB.all (cpOK 33554432 67108864) = true ∧
    sortedLt (fillTabB.map fun e ↦ e.2.2) = true ∧ reqsB.all reqOKB = true ∧ fillTabB.length = 340 ∧
    0 < opsB.length ∧ opsB.length ≤ (opsOf (levsB P17B) (sched6B P17B)).length := by
  have hge : reqsB.all (fun r => decide (NDB ≤ r.1)) = true := by decide +kernel
  have hlt : (reqsB.map fun r => (r.1 - NDB, r.2)).all
      (fun r => decide (r.1 < (srcsB.drop NDB).length)) = true := by decide +kernel
  have ht : fillTabB =
      let t := (buildTree (srcsB.drop NDB).length (srcsB.drop NDB)).1
      (reqsB.map fun r => (r.1 - NDB, r.2)).flatMap fun r => cpOf (getTree t r.1 default) r.2 := by
    unfold fillTabB
    rw [flatMap_getD_drop srcsB default NDB cpOf reqsB hge]
    have hmap : reqsB.flatMap (fun r => cpOf ((srcsB.drop NDB).getD (r.1 - NDB) default) r.2) =
        (reqsB.map fun r => (r.1 - NDB, r.2)).flatMap (fun r => cpOf ((srcsB.drop NDB).getD r.1 default) r.2) := by
      rw [List.flatMap_map]
    rw [hmap, flatMap_getD_tree (srcsB.drop NDB) default cpOf _ hlt]
  have hr : reqsB.all reqOKB =
      let t := (buildTree (srcsB.drop NDB).length (srcsB.drop NDB)).1
      (reqsB.map fun r => (r.1 - NDB, r.2)).all fun r => srcOKAt pzB nChB (getTree t r.1 default) := by
    change reqsB.all (fun r => srcOKAt pzB nChB (srcsB.getD r.1 default)) = _
    rw [all_getD_drop srcsB default NDB (srcOKAt pzB nChB) reqsB hge]
    have hmap : reqsB.all (fun r => srcOKAt pzB nChB ((srcsB.drop NDB).getD (r.1 - NDB) default)) =
        (reqsB.map fun r => (r.1 - NDB, r.2)).all (fun r => srcOKAt pzB nChB ((srcsB.drop NDB).getD r.1 default)) := by
      simp only [List.all_map, Function.comp_def]
    rw [hmap, all_getD_tree (srcsB.drop NDB) default (srcOKAt pzB nChB) _ hlt]
  rw [ht, hr]
  decide +kernel
theorem fill_okB : fillTabB.all (cpOK 33554432 67108864) = true ∧ (fillTabB.map fun e ↦ e.2.2).Nodup ∧
    reqsB.all reqOKB = true ∧ srcsB.length = (opsOf (levsB P17B) (sched6B P17B)).length ∧
    0 < opsB.length ∧ opsB.length ≤ (opsOf (levsB P17B) (sched6B P17B)).length ∧ fillTabB.length = 340 := by
  obtain ⟨a, b, c, d, e, f⟩ := fillTab_factsB
  exact ⟨a, nodup_of_sortedLt b, c, length_srcsOp _ _ _ _ _ _ _ _, e, f, d⟩
section Values
variable {I : Array Word} {Mf M : Mem} {S : Scheme} {c : Digest} {π : Proof} {L : Log} {h : List Ev}
end Values
def RowsDB (M : Mem) (h : List Ev) : Prop :=
  (commits h).length = 3 ∧
    ∀ i < 3, ((commits h).getD i default).1 = htB i ∧ ((commits h).getD i default).2.1 = zpB i + occB i ∧
      (∀ p, ∀ t < zpB i, (((commits h).getD i default).2.2 p).getD t 0 = 0) ∧
      ∀ p < 2 ^ htB i, ∀ t < occB i, rdK M (wBB i + occB i * p + t) =
        (((commits h).getD i default).2.2 p).getD (zpB i + t) 0
end Lvm6.XB
end BroadLvm6XBFill
section BroadLvm6XBClose
end BroadLvm6XBClose
end
