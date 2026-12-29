import Lvm6KProg
import LvmE2VKec
import Lvm6StmtPhase
-- New for lvm6 K1: the frozen statements of the tree batch and the sponge batch (BLUEPRINT §2.3 v3,
-- §5 T1/T2; `FORMAT6.md` §6.2, §6.3, §S). Frozen 2026-11-22 (`docs/lvm6/stages/K1-keccak.md`): a proof
-- never changes them.



set_option autoImplicit false
namespace Lvm6.K
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr (roundsFrom laneWord inState RegionValid)
open LeanVM.Protocol.EndToEnd.Front (Doomed Stable)
open Lvm.E2V
open Lvm.ASM (εS)
open RecursionFast
open Finset
open scoped ENNReal
def wordsAt (κ:ℕ) (q:Stack) (x base:ℕ):ℕ→UInt64:=fun j ↦ K.lane (q (x + 2 ^ κ * (base + j)))
def inTree (κ:ℕ) (q:Stack) (x:ℕ):KeccakState :=
  if x < 2 ^ (κ - 1) then nodeLanes (wordsAt κ q x 0) (wordsAt κ q x 4) else itemLanes (wordsAt κ q x 0)
def outW (κ:ℕ) (q:Stack) (x m:ℕ):K:=laneWord (roundsFrom 0 24 (inTree κ q x)) m
structure TreeOkG (κ:ℕ) (q:Stack) (h:Digest):Prop where
  wl : ∀ k,1≤k→k < 2 ^ (κ - 1) → ∀ m < 4,q (k + 2 ^ κ * m)=outW κ q (2 * k) m
  wr : ∀ k < 2 ^ (κ - 1),∀ m < 4,q (k + 2 ^ κ * (4 + m))=outW κ q (2 * k + 1) m
  root : ∀ m < 4,q (2 ^ κ * (4 + m))=K.ofLane (dLane h m)
def TreeOkGStmt:Prop :=
  ∀ (k:ℕ) (q:Stack) (h:Digest),TreeOkG (k + 1) q h→TreeOkAt k q h
def TreeOkGHonestStmt:Prop :=
  ∀ (k:ℕ) (xs:List Digest),xs.length=2 ^ k →
    ∃ q:Stack,TreeOkG (k + 1) q (dataRoot xs)∧blocksOfAt k q=xs
abbrev SClaim:Type:=List E2 × E2
def ColTrue (n:ℕ) (q:ℕ→K) (c:SClaim):Prop:=c.1.length=n∧stepMleK n c.1 q=c.2
def SlicesTrue6 (n:ℕ) (q:ℕ→K) (pt s:List E2):Prop :=
  pt.length=n∧s.length=64 ∧ ∀ i < 64,
    s.getD i 0 = ∑ x∈range (2 ^ n),eqAtF pt x * bitF ((q x).toBitVec.getLsbD i)
def treeCols (κ:ℕ) (h:Digest) (out:TreeOut):List SClaim :=
  (List.range 4).map (fun m ↦ (out.ρ ++ [0] ++ bitsF m 3 ++ [0],
      out.dd.getD m 0 + eqAtF out.ρ 0 * kF (out.δ.getD m 0))) ++
    (List.range 4).map (fun m ↦ (out.ρ ++ [0] ++ bitsF (4 + m) 3 ++ [0],out.dd.getD (4 + m) 0)) ++
    (List.range 4).map (fun m ↦ (bitsF 0 κ ++ bitsF (4 + m) 3 ++ [0],kF (K.ofLane (dLane h m))))
def TreeClaims (κ:ℕ) (q:Stack) (h:Digest) (out:TreeOut):Prop :=
  (∀ c∈treeCols κ h out,ColTrue (κ + 4) q c)∧SlicesTrue6 (κ + 4) q out.en.pt out.en.s
def TreeShape (κ:ℕ) (out:TreeOut):Prop :=
  out.δ.length=4∧out.ρ.length=κ - 1∧out.dd.length=8∧out.o.length=25 ∧
    out.hd.lanes.length=5∧ClaimShapeF (κ - 5) out.hd.claim ∧
    out.en.ϱ.length=8∧out.en.pt.length=κ + 4∧out.en.s.length=64
def TreeSpecStmt (κ:ℕ):Prop :=
  ∀ {β:Type} [Finite β] (C:List Ev→Set β),Stable C→(∀ hh,(C hh).ncard≤1) →
    ∀ (stk:β→Stack) (h:Digest) (R:β→Prop) (T:ℝ≥0∞),T≤εS →
      Nonempty (Spec (treeProg κ) (Doomed C (fun q ↦ TreeOkG κ (stk q) h∧R q))
        (fun out hist ↦ TreeShape κ out ∧
          Doomed C (fun q ↦ TreeClaims κ (stk q) h out∧R q) hist) εS 0 T)
def treeColsS (κ:ℕ) (h:Digest) (out:TreeOut):List SClaim:=treeCols κ h out
theorem treeColsS_perm (κ:ℕ) (h:Digest) (out:TreeOut) :
    (treeColsS κ h out).Perm (treeCols κ h out) :=
  List.Perm.refl _
def toS (κ:ℕ) (h:Digest) (out:TreeOut):Lvm6.TreeOut :=
  ⟨⟨out.en.pt,fun z ↦ out.en.s.getD z 0⟩,(treeColsS κ h out).map fun c ↦ (fun pt ↦ eqPt c.1 pt,c.2)⟩
def treeProgS (sh:Lvm6.Shape) (x:Lvm6.Hdr):VerifierProgram Lvm6.TreeOut :=
  if sh.M=sh.logN + 5∧4≤sh.logN then
    treeProg (sh.logN + 1) >>= fun out ↦ pure (toS (sh.logN + 1) x.h out)
  else VerifierProgram.fail
def TreeBridgeStmt:Prop:=(∀ κ,5≤κ→TreeSpecStmt κ)→Stmt.treeSpec treeProgS
end Lvm6.K
