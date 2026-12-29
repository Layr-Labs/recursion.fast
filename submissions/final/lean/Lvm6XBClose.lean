import Lvm6XBHist
import Lvm6VTwBReg
import Subfield32TwinVTwBW
import Lvm6XFillG
import CombinedFollow
import Lvm6PhBTyCheck

section BroadPackedBundle0286

section ScopeSubfield32TwinVTwBF
-- Fast twin of `Subfield32.SpecB.progB` (`A3b`: `M_32 = 22`, zero `p_B`, `Phi_two` (`Ti0` + `Ti1`), `W = h31` `E(13)`, `Ring32`).

set_option autoImplicit false

namespace Lvm6.Subfield32.Fast
open Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ty (TInst6 phiVarsE)
open Lvm6.QD (TyLayOk StreamRegs6)

/-! ## The decision -/

/-- The header bytes of a shape-B proof. -/
def hdrBytesB (π : ByteArray) : List UInt8 := bl (π.extract 0 (Lvm6.V.hdrLen (toVB P17B)))

theorem hdrBytesB_eq (π : ByteArray) : hdrBytesB π = (bl π).take (Lvm6.V.hdrLen (toVB P17B)) := by
  rw [hdrBytesB, bl_extract, List.drop_zero, Nat.sub_zero]

end Lvm6.Subfield32.Fast

end ScopeSubfield32TwinVTwBF
end BroadPackedBundle0286

section BroadLvm6XBFill
-- Shape B (`M = 22`, `081-43L-23`): the fill block (`fillIRB`, 596 copies = 12,520 steps) and
-- shared event/source/cell helpers (`ChFB`, `HiFB`, `SFB`, `NDB`, `reqsB`, `fillTabB`, `fill_okB`,
-- `ev_atB`, `req_smpB`, `req_rdB`, `RowsDB`, `notin_dstsB`).

set_option autoImplicit false

namespace Lvm6.XB

open RecursionFast Lvm Lvm.X Lvm.FS Lvm6.Whir
open LeanVM.Protocol.Compile (Ev VerifierProgram commits)
open LeanVM.Parameters (E E2 e2OfE)
open Lvm6.X

/-! ## The fill block (`25x24x24-TIGHT-b228`) -/

/-- The operations of a two-OOD-point mid-level tail (definitionally identical to `Subfield32.Deployed.tailOps2`). -/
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

/-- **The two mid-level tails** (`T0-3L-S6D4-Mid` next heights 24, 24; widths 32, 32; `ko = [14, 10]`, `kq = [4, 3]`, `nBind = [352, 272]`). -/
def tailsB : ℕ → List Op
  | 0 => tailOps2B 6 24 32 14 4 0 352
  | _ => tailOps2B 4 24 32 10 3 1 272

/-- **The 3-level opening's operations** (fold `[6, 4, 4]`, 132 final scalars + `.smp` bind + 3 draws + `opn 2`, `tail = 0`). -/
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

/-- The events of tail `i`. -/
def tlDB (i : ℕ) : ℕ := (tailsB i).length

/-- Level `i`'s first event in the opening's log. -/
def baseDB : ℕ → ℕ
  | 0 => 0
  | i + 1 => baseDB i + 7 * rndB i + tlDB i

/-- The opening's first event in the history at Shape B (`699`). -/
def NDB : ℕ := 699

/-- **The requests**: 3 levels' `(6+4+4)*2 = 28` challenges + 2 mid levels' `(6+4) = 10` high parts + `132` final scalars. -/
def reqsB : List (ℕ × ℕ) :=
  ((List.range 3).flatMap fun i ↦ (List.range (rndB i)).flatMap fun k ↦
    [(NDB + baseDB i + 7 * k + 5, FDep.ch i k), (NDB + baseDB i + 7 * k + 6, FDep.ch i k + 2)]) ++
  ((List.range 2).flatMap fun i ↦ (List.range (rndB i)).map fun k ↦
    (NDB + baseDB i + 7 * rndB i + k, FDep.hi i + 2 * k)) ++
  ((List.range 132).map fun k ↦ (NDB + baseDB 2 + 7 * 4 + k, FDep.s + 2 * k))

/-- **The copies** (`340` word copies). -/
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

/-! ## Rows and destination frame -/

def RowsDB (M : Mem) (h : List Ev) : Prop :=
  (commits h).length = 3 ∧
    ∀ i < 3, ((commits h).getD i default).1 = htB i ∧ ((commits h).getD i default).2.1 = zpB i + occB i ∧
      (∀ p, ∀ t < zpB i, (((commits h).getD i default).2.2 p).getD t 0 = 0) ∧
      ∀ p < 2 ^ htB i, ∀ t < occB i, rdK M (wBB i + occB i * p + t) =
        (((commits h).getD i default).2.2 p).getD (zpB i + t) 0

end Lvm6.XB
end BroadLvm6XBFill

section BroadLvm6XBClose
-- Shape B (`M = 22`, `CONV-SIZE-25b`): re-export of `Lvm6XBFill` (the live Subfield32 descent
-- budget and semantic bridge live in `Subfield32Budget` and `Subfield32GlueXBClose`).
end BroadLvm6XBClose
