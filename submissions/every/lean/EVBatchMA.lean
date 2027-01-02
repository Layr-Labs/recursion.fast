import EVValues

set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 1200000

namespace Lvm6.Node2.EV.CCHar

open RecursionFast Lvm Lvm.Replay Lvm6.Q Lvm6.QK Lvm6.Node Lvm6.Node.Dep
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V LeanVM.Parameters
open Lvm6.Node2.EV Lvm6.Node2.EV.OpenSlots Lvm6.Node2.EV.Row
open Lvm6.K.RideP.EV Lvm6.AsmFrob6 Lvm6.QC.Frob6 Lvm6.QC.L1PQ2 Lvm6.QC.PQ2
open Lvm6.Whir.PQ Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.TermP1 Lvm6.Whir.PQ.BLD Lvm6.Whir.PQ2Bridge
open Lvm6.PQ2Params17
open Multiproof.SmallCaps

open Lvm6.FrobK Lvm6.QC

theorem frobIsMA (ν : ℕ) (p t : List E2) (x : E2) (q u : List E2) (y μ : E2) (rl : List (E2 × E2)) :
    IsMA ν (frobBundle p t x q u y μ rl).claim.1 :=
  FrobB.MA.halves rl (FrobB.MA.merge (sliceB_ma ν p (fun i => t.getD i 0) x)
    (sliceB_ma ν q (fun i => u.getD i 0) y) μ) 0

theorem ma_ev {M : Mem} {o : Lvm6.QR.EV.RideOutEV} {Ti : Ty.TInst6} {x : Hdr}
    {c0 : StackClaim6} {r : StackClaim6 × List StackClaim6}
    (h0 : Claim0AtEV M c0) (hmid : MiddleRep M Ti x o r) :
    Whir.MA 22 (Whir.w₀ (evBatch M (laneAt geo2 i2R) c0 r)).2 ∧
    Whir.MA 22 (fun y => (evBatch M (laneAt geo2 i2R) c0 r).1 (y.drop 5 ++ y.take 5)) := by
  suffices h : Whir.MA 22 (fun y => (evBatch M (laneAt geo2 i2R) c0 r).1 (y.drop 5 ++ y.take 5)) from
    ⟨MA_ofFn_getD 22 _ h, h⟩
  obtain ⟨⟨ot, d⟩, -, hr1, hr2⟩ := hmid
  refine Lvm6.Node.Fin.MA_rot (Lvm6.Node.Fin.isMA_batch _ _ fun c hc => ?_) 22 5
  rw [placeCFrob, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
    List.singleton_append, hr2] at hc
  simp only [List.mem_cons, List.mem_append] at hc
  rcases hc with rfl | rfl | (hc | hc) | hc
  · exact fun ν => (Lvm6.isMA_eqPt _ ν).congr fun p _ => h0.w p
  · rw [hr1]
    intro ν
    exact frobIsMA ν _ _ _ _ _ _ _ _
  · simp only [treeClaimsFrob, List.mem_map] at hc
    obtain ⟨c', -, rfl⟩ := hc
    exact fun ν => Lvm6.isMA_eqPt _ ν
  · simp only [spClaimsEV, SP.spS, List.mem_cons, List.mem_append, List.mem_map, List.mem_range,
      List.not_mem_nil, or_false] at hc
    rcases hc with rfl | ⟨l, -, rfl⟩ | rfl | rfl | rfl | rfl
    · exact fun ν => Lvm6.isMA_eqPt _ ν
    · exact fun ν => Lvm6.isMA_eqPt _ ν
    all_goals
      intro ν
      dsimp only [SP.cY, SP.cIn, SP.cM, SP.cX]
      exact Lvm6.isMA_finsetSum _ _ fun _ _ => (Lvm6.isMA_eqPt _ _).smul _
  · simp only [Ty.claimsOnStack, Ty.typedClaimsE, List.map_cons, List.map_nil, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with (rfl | rfl) | (rfl | rfl)
    · exact Lvm6.isMA_above _ (Lvm6.isMA_regClaimE _ _ _ _ _)
    · exact Lvm6.isMA_above _ (Lvm6.isMA_regClaimE _ _ _ _ _)
    · exact Lvm6.isMA_regClaimE _ _ _ _ _
    · exact Lvm6.isMA_regClaimE _ _ _ _ _


end Lvm6.Node2.EV.CCHar
