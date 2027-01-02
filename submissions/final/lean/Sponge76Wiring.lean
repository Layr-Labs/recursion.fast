import Sponge76Scalar
import Sponge76Execution
import Child76Packet
section
namespace Trial.Entry.Capture.Sponge
open RecursionFast LeanVM.Parameters Lvm Lvm.Loop Lvm.Loop.Build Lvm.QSig Lvm.Typed
open Lvm6 Lvm6.Tower32 Lvm6.Node.Dep Lvm6.Inner4Ary Lvm6.Inner4Ary.Node Lvm.E2V
open Packed674 Packed674.Unified.Terminal Packed674.Unified.Terminal.Placement
open Packed674.Columns14.Internal (cell)
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
noncomputable section
def scalarAddress (y : Nat) : Prop :=
  (trY ≤ y ∧ y < trY+34643) ∨ (sigY ≤ y ∧ y < sigY+597) ∨ (xsY ≤ y ∧ y < mdY+4)
variable (z : Idx → E2)
def readsScalar (u : Nat → FK) :=
  ∀ y, scalarAddress y → u y = FK.ofBF64 (scalarView z spans y)
structure Cells76 (M : Mem) : Prop where
  wire : SignatureWiring z M.k
  trace : StreamWiring z M
  sigma : ∀ i < 597, M.k (sigI4.sg+i) = FK.ofBF64 (stack z (950272+34643+i))
theorem cell_of {ly : Lay} {c w n : Nat} (h : cellsAtRB ly c w n = true) (u : Nat → FK)
    {i : Nat} (hi : i < n) : (memOf ly u).k (c+i) = u (w+i) := by
  obtain ⟨nc,addr⟩ := cellsAtRB_sound h i hi
  change (ly.cst? _).getD (u (ly.wordK _)) = _
  rw [nc,Option.getD_none,addr]
theorem cells_of {ly : Lay} {u : Nat → FK}
    (ok : aliases ly = true) (read : readsScalar z u) :
    Cells76 z (memOf ly u) := by
  simp only [aliases,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨tr,sg⟩,_⟩,x⟩,y⟩,md⟩,_⟩ := ok
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · intro r hr l hl
    have eq : sigI4.xs + 17*r+l = xsC + 17*(60+r)+l := by
      simp only [sigI4,sigI,ksRowOff4]; omega
    rw [eq,laneCheck_sound x (by decide) u (by omega) hl,
      read _ (Or.inr (Or.inr (by unfold mdY ysY; omega))),x_read z r l hr hl]
    rfl
  · intro r hr l hl
    have eq : sigI4.ys + 4*r+l = ysC + 4*(60+r)+l := by
      simp only [sigI4,sigI,ksRowOff4]; omega
    rw [eq,laneCheck_sound y (by decide) u (by omega) hl,
      read _ (Or.inr (Or.inr (by unfold mdY ysY; omega))),y_read z r l hr hl,
      outWord,stateWord,min_eq_left (by omega : 2038+r ≤ 2559),Nat.mul_comm 2560]
    rfl
  · intro l hl
    have h := laneCheck_sound md (by decide) u (by decide : 0 < 1) hl
    simp only [mul_zero,Nat.add_zero,one_mul] at h
    change (memOf ly u).k (mdC+l) = _
    rw [h,read _ (Or.inr (Or.inr (by unfold mdY ysY; omega))),md_read z l hl,
      outWord,stateWord,min_eq_left (by decide : 2037 ≤ 2559),Nat.mul_comm 2560]
    rfl
  · intro i hi
    rw [cell_of tr _ (by omega),read _ (Or.inl (by omega)),trace_read z i hi]
    rfl
  · intro i hi
    change (memOf ly u).k (sgC+i) = _
    rw [cell_of sg _ hi,read _ (Or.inr (Or.inl (by omega))),sigma_read z i hi]
end
end Trial.Entry.Capture.Sponge
end
section
namespace Trial.Entry.Capture.Sponge
open RecursionFast LeanVM.Parameters Lvm Lvm.Loop Lvm.Loop.Build Lvm.QSig Lvm.Typed
open Lvm6 Lvm6.Tower32 Lvm6.Node.Dep Lvm6.Inner4Ary Lvm6.Inner4Ary.Node Lvm.E2V
open Lvm.X (lanesOf)
open Lvm6.X Lvm6.Inner4Ary.Out Lvm6.Inner4Ary.Link4 Lvm6.Inner4Ary.Ty2
open Packed674 Packed674.Unified Packed674.Unified.Terminal
open Packed674.Columns14.Internal (cell)
open Trial.Entry.Child76 (spec76 out_ok Satisfied76 HeaderFacts76 head76)
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
noncomputable section
def stackPacket (q : Stack) : Signed :=
  let tr := readTrace6 (blkLens spec76.trBlks) (Emit.lane q)
  ⟨reassemble4 Replay.plan tr,tr,sigOf (Emit.lane q) 34643⟩
attribute [local irreducible] Replay.plan reassemble4
variable (z : Idx → E2)
theorem stream_lane (i : Nat) :
    Emit.lane (Bridge.unpack z) i = (K.lane (stack z (950272+i))).toBitVec := rfl
theorem packet_trace {M : Mem} (w : Cells76 z M) :
    (Child76.packet M).tr = (stackPacket (Bridge.unpack z)).tr := by
  have n : 6 + lanesOf (blkLens spec76.trBlks) = 34643 := (plan4OutFacts_of_ok out_ok).hTot
  rw [Child76.packet_trace]
  refine readTrace6_congr _ fun i hi => ?_
  rw [Child76.lane,w.trace i (by omega),stream_lane]
  rfl
theorem packet_sigma {M : Mem} (w : Cells76 z M) :
    (stackPacket (Bridge.unpack z)).σ = (Child76.packet M).σ := by
  apply sigOf_eq_sigAt4
  intro i hi
  rw [w.sigma i hi,stream_lane,Nat.add_assoc]
  rfl
theorem packet_eq {M : Mem} (w : Cells76 z M) :
    Child76.packet M = stackPacket (Bridge.unpack z) := by
  have h := packet_trace z w
  have e := packet_sigma z w
  change (⟨reassemble4 Replay.plan (Child76.packet M).tr, (Child76.packet M).tr,
    (Child76.packet M).σ⟩ : Signed) = _
  rw [h,← e]
  rfl
theorem authenticated {a b : Array Nat} {ly : Lay} {u : Nat → FK} {stmt : Digest}
    (sat : Satisfied76 a b ly u)
    (flag : (memOf ly u).k (pbC+1) = 1) (ha : a.size = 7) (hb : b.size = 4)
    (ok : aliases ly = true) (read : readsScalar z u) (s : valid z)
    (dig : ∀ l < 4, stack z (cell l 2487) = (digWordK stmt l).toBF64) :
    let M := memOf ly u
    let p := stackPacket (Bridge.unpack z)
    HeaderFacts76 M sigI4 ∧ stmt = nodeStmt (head76 M).A (head76 M).B ∧
      SigOk (head76 M).vk (traceDigest p.tr) p.σ = true := by
  have w := cells_of z ok read
  obtain ⟨h,n,sig⟩ := authenticate_of_cells z sat flag ha hb s w.wire w.trace
  rw [packet_eq z w] at sig
  exact ⟨h,(digest_eq z stmt dig).trans n,sig⟩
end
end Trial.Entry.Capture.Sponge
end
