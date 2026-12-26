import SparsePack014

namespace Packed674.Unified.Terminal
open RecursionFast LeanVM.Parameters Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V Lvm.QSig Lvm.QLink
open Lvm6 Lvm6.Q Lvm6.QK Lvm6.QC Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Node.Asm Lvm6.Node.BitsS
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Rel Lvm6.Inner4Ary.Phases
open Lvm6.Inner4Ary.Link4 Lvm6.Inner4Ary.SpD8 Lvm6.Inner4Ary.Ty2 Lvm6.Inner4Ary.Whir4Ext Lvm6.Inner4Ary.Node
open Emit (plan openings)
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 30000
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol hiding Digest
open LeanVM.Protocol.Compile hiding Proof Bytes Word
def treeGenerators (t : TreeOutC) (z one : C2) : List (List C2 → Cell → BM (List C2)) :=
  [eqBitsEvenFanG t.ρ 3, fun x _ => do
    let e0 ← eqAtG z one (x.take 18) 0
    let eTop ← g2Mul e0 (x.getD 20 z) z
    eqTreeScaledG z eTop ((x.drop 18).take 2)]

def treeParts (outT : Lvm6.K.TreeOut) (h : Digest) : List (List Lvm6.Ring.Claim) :=
  [((List.range 8).map fun m => (fun pt => eqPt (outT.ρ ++ [0] ++ bitsF m 3) pt,
      if m < 4 then outT.dd.getD m 0 + eqAtF outT.ρ 0 * kF (outT.δ.getD m 0) else outT.dd.getD m 0)),
   ((List.range 4).map fun m => (fun pt => eqPt (bitsF 0 18 ++ bitsF (4 + m) 3) pt,
      kF (K.ofLane (dLane h m))))]

theorem treeParts_eq (outT : Lvm6.K.TreeOut) (h : Digest) :
    (treeParts outT h).flatten = treeCols4 h outT := by
    unfold treeParts
    have h8 : ((List.range 8).map fun m => (fun pt => eqPt (outT.ρ ++ [0] ++ bitsF m 3) pt,
        if m < 4 then outT.dd.getD m 0 + eqAtF outT.ρ 0 * kF (outT.δ.getD m 0) else outT.dd.getD m 0)) =
        ((List.range 4).map fun m => (fun pt => eqPt (outT.ρ ++ [0] ++ bitsF m 3) pt,
          outT.dd.getD m 0 + eqAtF outT.ρ 0 * kF (outT.δ.getD m 0))) ++
        ((List.range 4).map fun m => (fun pt => eqPt (outT.ρ ++ [0] ++ bitsF (4 + m) 3) pt,
          outT.dd.getD (4 + m) 0)) := by
      rw [show List.range 8 = List.range 4 ++ (List.range 4).map (4 + ·) by decide, List.map_append, List.map_map]
      refine congrArg₂ (· ++ ·) (List.map_congr_left fun m hm => by have hm4 := List.mem_range.mp hm; simp [hm4])
        (List.map_congr_left fun m _ => by simp only [Function.comp_def, show ¬ (4 + m < 4) by omega, ↓reduceIte])
    rw [h8]

    simp only [List.flatten_cons,List.flatten_nil,List.append_nil,treeCols4,List.append_assoc]

theorem treeGenerators_ok {M : Mem} {t : TreeOutC} {o : PureOutE} {r : Results}
    {z one : C2} (hz2 : ev2 M z = 0) (hone2 : ev2 M one = 1)
    (rep : Matches M t o r) (y : Hdr4) :
    List.Forall₂ (fun G cs => ClaimsAtN 21 (fun M' => M' = M) cs G)
      (treeGenerators t z one) (treeParts r.tree y.h) := by
  have hz : z.val M = 0 := FE2.toE2_injective hz2
  have hρLen := rep.treeShape.1
  unfold treeGenerators treeParts
  refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)
  · exact eqBitsEvenFanG_okN 21 _ t.ρ r.tree.ρ 3 (by omega) _ fun M' hMM => by rw [hMM]; exact rep.tree.2.1
  intro c M' hM x hxlen gate _
  subst M'
  apply hsA_of_hs
  have hlen2 : ((x.drop 18).take 2).length = 2 := by simp [hxlen]
  refine hs_bind (hs_eqAtG hz hone2 _ _) fun e0 he0 =>
    hs_bind (hs2_mul e0 (x.getD 20 z) z) fun eTop heTop =>
      hs_mono (hs_eqTreeScaledG hz2 _ eTop) fun tree htree => ?_
  rw [htree, hlen2, List.map_map]
  refine List.map_congr_left fun m hm => ?_
  have hm4 : m < 4 := List.mem_range.mp hm
  simp only [Function.comp_def]
  rw [heTop, hz2, add_zero, he0, Lvm6.QC.ev2_getD hz2, List.map_take, List.map_take, List.map_drop,
    eqPt_append, eqPt_comm (bitsF 0 18), eqPt_bitsF, show (bitsF 0 18 : List E2).length = 18 by simp,
    eqPt_comm (bitsF (4 + m) 3), eqPt_bitsF]
  have h18 : (x.map (ev2 M)).take 18 = ((x.map (ev2 M)).take 18).take 18 := by simp
  have hd3 : ((x.map (ev2 M)).drop 18).take 3 =
      ((x.map (ev2 M)).drop 18).take 2 ++ [(x.map (ev2 M)).getD 20 0] := by
    have hlt : 20 < (x.map (ev2 M)).length := by simp [hxlen]
    rw [show (3 : ℕ) = 2 + 1 from rfl, List.take_add, List.drop_drop,
      List.drop_eq_getElem_cons hlt, List.take_succ_cons, List.take_zero, List.getD_eq_getElem _ _ hlt]
  rw [hd3, eqAtF_append, show (((x.map (ev2 M)).drop 18).take 2).length = 2 by simp [hxlen],
    eqAtF_mod _ (4 + m), show (((x.map (ev2 M)).drop 18).take 2).length = 2 by simp [hxlen],
    show (4 + m) % 2 ^ 2 = m by omega, show (4 + m) / 2 ^ 2 = 1 by omega, List.take_take, Nat.min_self]
  simp only [Lvm.E2V.eqAtF, Nat.one_mod, ↓reduceIte, mul_one]
  ring

end Packed674.Unified.Terminal
