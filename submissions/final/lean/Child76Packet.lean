import Child76Spec
import Child76Facts
import TerminalParse
namespace Trial.Entry.Child76
open RecursionFast LeanVM.Parameters Lvm Lvm.Loop Lvm.QSig Lvm.QLink
open Lvm6 Lvm6.Q Lvm6.Node Lvm6.Node.Dep Lvm6.Inner4Ary Lvm6.Inner4Ary.Node
open Lvm6.X Lvm6.Inner4Ary.Out Lvm6.Inner4Ary.Link4
open Lvm.X (wsAt wsAt_drop wsAt_take digW digW_toList lanesOf length_wsAt walk entAt q0Ent bArr_size)
open Packed674.Unified Packed674.Unified.Terminal
open Trial.Replay (plan)
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 30000
def lane (M : Mem) (i : Nat) := (M.k (sbC+i)).val.toBitVec
attribute [local irreducible] Replay.plan reassemble4
theorem packet_trace (M : Mem) :
    (packet M).tr = readTrace6 (blkLens spec76.trBlks) (lane M) := by
  have f := plan4OutFacts_of_ok out_ok
  have n : 6 + lanesOf (blkLens spec76.trBlks) = 34643 := f.hTot
  exact decode6_readTrace4 (nL := 2^16) (P := plan) (lane M)
    f.hPlens (fun l hl => (f.hLens8 l hl).1) (by omega)
theorem proof_wire (M : Mem) : (packet M).π =
    reassemble4 plan (readTrace6 (blkLens spec76.trBlks) (lane M)) := by
  rw [← packet_trace]
  rfl
attribute [local irreducible] packet
theorem packet_size (M : Mem) : (packet M).π.size = 161872 := by
  have e : (packet M).π.size = (packet M).π.data.toList.length := by simp
  have hw := JointParts.words out_ok (lane M)
  rw [e,proof_wire,hw.1,wordsBytes_length,hw.2.1]
  rfl
private theorem traced (ls : List Nat) (W : Nat → Word)
    (aligned : ∀ l ∈ ls, l % 8 = 0) :
    (readTrace6 ls W).map (fun e => e.1.size) = 7 :: ls := by
  have rest (u : Nat) :
      ((walk u ls).map (fun x => entAt W x.1 x.2)).map (fun e => e.1.size) = ls := by
    induction ls generalizing u with
    | nil => rfl
    | cons l ls ih =>
      have h := aligned l (by simp)
      rw [Lvm.X.walk,List.map_cons,List.map_cons,ih (fun x hx => aligned x (by simp [hx])) _]
      simp only [entAt,bArr_size,wordsBytes_length,length_wsAt,List.cons.injEq,and_true]
      omega
  rw [readTrace6,List.map_cons,rest]
  simp [q0Ent,wordBytes_length]
theorem packet_lengths (M : Mem) : (packet M).tr.map (fun e => e.1.size) = Replay.lengths76 := by
  rw [packet_trace]
  have f := plan4OutFacts_of_ok out_ok
  exact (traced _ _ (fun l hl => (f.hLens8 l hl).1)).trans
    (f.hPlens.symm.trans (eq_of_beq lengths))
theorem bounds : Replay.lengths76.length = 1624 ∧
    Replay.lengths76.all (fun n => decide (n ≤ 8320)) = true := by decide +kernel
theorem packet_bounds (M : Mem) :
    (packet M).tr.length = 1624 ∧ ∀ e ∈ (packet M).tr, e.1.size ≤ queryCap := by
  have h := packet_lengths M
  refine ⟨by simpa only [List.length_map] using (congrArg List.length h).trans bounds.1,?_⟩
  intro e he
  have hx : e.1.size ∈ Replay.lengths76 := h ▸ List.mem_map_of_mem (f := fun z => z.1.size) he
  exact (of_decide_eq_true (List.all_eq_true.mp bounds.2 _ hx)).trans (by decide)
end Trial.Entry.Child76
