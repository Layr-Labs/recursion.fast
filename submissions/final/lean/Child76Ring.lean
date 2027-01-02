import Child76Reduce
namespace Trial.Entry.Child76.Refine
open Packed674 Packed674.Unified Packed674.Unified.Terminal
open Trial.Replay (plan)
open RecursionFast LeanVM.Parameters Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V Lvm.QSig Lvm.QLink
open Lvm6 Lvm6.Q Lvm6.QK Lvm6.QC Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Node.Asm Lvm6.Node.BitsS
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Rel Lvm6.Inner4Ary.Phases
open Lvm6.Inner4Ary.Link4 Lvm6.Inner4Ary.SpD8 Lvm6.Inner4Ary.Ty2 Lvm6.Inner4Ary.Whir4Ext Lvm6.Inner4Ary.Node
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 30000
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol hiding Digest
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Cost (geo itree isp ity iring iopen)
open Lvm6.Inner4Ary.Out
open Lvm.X (digW wsAt)
open private Lvm6.Inner4Ary.Node.afterV_of_runsO_bl from InnerNodeOpening
variable {M : Mem} {q : Stack} {pub : Nat → K}
  {t : TreeOutC} {o : PureOutE} {r : Results}
theorem stack_values (rep : Matches M t o r)
    {z : C2} {tv : List C2} (hz2 : ev2 M z = 0)
    (hprTv : tv.map (ev2 M) = (List.range 4).map fun m =>
      (t.dd.map (ev2 M)).getD m 0 + eqAtF (t.ρ.map (ev2 M)) 0 * kF (kv M (t.δ.getD m z.re))) :
    (r.stackClaims M (treeHeader (head76 M))).map (·.2) = (ringValues t o z tv).map (ev2 M) := by
    obtain ⟨hδ,hρ,hdd,_,_,_⟩ := rep.tree
    obtain ⟨_,hSpV,_,hSpCout,_,_⟩ := rep.sponge
    have hSpShape := rep.spongeShape
    have hLkVals := rep.link.2.2.2
    have hvsLen := rep.linkShape.2.2
    have hTyRv := rep.typed.2.2.2.2
    have hzk : kv M z.re = 0 := kv_re_zero hz2
    have hC1 : (commitClaims M).map (·.2) = (geo.scalarsAt 2).map (ev2 M) := by
      rw [scalar_lanes]; rfl
    have hC2 : ((List.range 4).map fun m => r.tree.dd.getD m 0 + eqAtF r.tree.ρ 0 * kF (r.tree.δ.getD m 0)) =
        tv.map (ev2 M) := by
      rw [hprTv]
      apply List.map_congr_left; intro m _
      have hδM : r.tree.δ.getD m 0 = kv M (t.δ.getD m z.re) := by
        rw [← hδ, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases t.δ[m]? <;> simp [hzk]
      rw [← hdd, hδM, ← hρ]
    have hC3 : ((List.range 4).map fun m => r.tree.dd.getD (4 + m) 0) =
        ((List.range 4).map fun m => t.dd.getD (4 + m) z).map (ev2 M) := by
      rw [List.map_map]; apply List.map_congr_left; intro m _
      simp only [Function.comp_def, ← hdd, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases t.dd[4 + m]? <;> simp [hz2]
    have hC4 : ((List.range 4).map fun m => kF (K.ofLane (dLane (treeHeader (head76 M)).h m))) =
        ((List.range 4).map fun m => (⟨hdrLaneC (21 + m), z.re⟩ : C2)).map (ev2 M) := by
      rw [List.map_map]; apply List.map_congr_left; intro m hm
      have hm4 := List.mem_range.mp hm
      simp only [Function.comp_def, ev2_mk]
      rw [high_word M hm4, hzk]; rfl
    have hTC : (treeCols4 (treeHeader (head76 M)).h r.tree).map (·.2) =
        ((List.range 4).map fun m => r.tree.dd.getD m 0 + eqAtF r.tree.ρ 0 * kF (r.tree.δ.getD m 0)) ++
        ((List.range 4).map fun m => r.tree.dd.getD (4 + m) 0) ++
        ((List.range 4).map fun m => kF (K.ofLane (dLane (treeHeader (head76 M)).h m))) := by
      simp only [treeCols4, List.map_append, List.map_map, Function.comp_def]
    have hSpVMap : ((List.range 25).map fun l => r.sponge.2.1.getD l 0) = o.sp.v.map (ev2 M) := by
      rw [hSpV]
      refine List.ext_getElem (by simp [hSpShape.2.1]) fun i hi _ => ?_
      simp only [List.getElem_map, List.getElem_range]
      exact List.getD_eq_getElem r.sponge.2.1 0 (by rw [hSpShape.2.1]; simpa using hi)
    have hLkVMap : [r.link.vals.getD 0 0, r.link.vals.getD 1 0, r.link.vals.getD 2 0,
        r.link.vals.getD 3 0, r.link.vals.getD 4 0, r.link.vals.getD 5 0] = o.link.vals.map (ev2 M) := by
      rw [hLkVals]
      match hvs : r.link.vals, hvsLen with
      | [a0, a1, a2, a3, a4, a5], _ => rfl
    have hTyVMap : [r.typed.rv.getD 1 0, r.typed.rv.getD 2 0, r.typed.rv.getD 0 0, r.typed.rv.getD 3 0] =
        [o.ty.rv.getD 1 z, o.ty.rv.getD 2 z, o.ty.rv.getD 0 z, o.ty.rv.getD 3 z].map (ev2 M) := by
      simp only [List.map_cons, List.map_nil, Lvm6.QC.ev2_getD hz2, hTyRv]
    have hSpClV : (spClaims4 r.sponge r.link).map (·.2) =
        [r.sponge.2.2.1.cout] ++ ((List.range 25).map fun l => r.sponge.2.1.getD l 0) ++
        [r.link.vals.getD 0 0, r.link.vals.getD 1 0, r.link.vals.getD 2 0,
         r.link.vals.getD 3 0, r.link.vals.getD 4 0, r.link.vals.getD 5 0] := by
      simp only [spClaims4, List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def]
    have hTyClV : (ty2Claims4At layLeaf4 layPure4 true r.typed).map (·.2) =
        [r.typed.rv.getD 1 0, r.typed.rv.getD 2 0, r.typed.rv.getD 0 0, r.typed.rv.getD 3 0] := by
      simp only [ty2Claims4At, reg2Claim4, List.map_cons, List.map_nil]
    have lift (b : Bool) (cs : List StackClaim6) :
        (cs.map (extendClaim 21 b)).map (·.2) = cs.map (·.2) := by rw [List.map_map]; rfl
    simp only [Results.stackClaims,claims,Results.high,Results.low,ringValues,List.map_append,
      lift,hC1,hTC,hC2,hC3,hC4,hSpClV,hTyClV,← hSpCout,hSpVMap,hLkVMap,hTyVMap,
      List.map_cons,List.map_nil,List.append_assoc]
theorem batch_after {ctx : Ctx} {p : Ptr} {vs : List V.Val} {gate : Cell}
    (rep : Matches M t o r) (g : gate.val M = 1)
    {z : C2} {tv : List C2} (hz2 : ev2 M z = 0)
    (hprTv : tv.map (ev2 M) = (List.range 4).map fun m =>
      (t.dd.map (ev2 M)).getD m 0 + eqAtF (t.ρ.map (ev2 M)) 0 * kF (kv M (t.δ.getD m z.re)))
    (ring : Plain M [.B,.G 17,.D 32] (geo.laneAt iring) vs)
    (ok : Ok ctx M (ringPhaseGen 17 t.s o.sp.s (ringValues t o z tv) (geo.laneAt iring) gate) p) :
    let sl := slices (r.high (treeHeader (head76 M))) r.low
    let st := r.stackClaims M (treeHeader (head76 M))
    let rp := (ringPhaseGen 17 t.s o.sp.s (ringValues t o z tv) (geo.laneAt iring) gate p).1
    ∃ cl, afterV (Unified.batch 17 sl st) vs = some (.ret cl) ∧ RingPhRep sl st M rp cl := by
  let sl := slices (r.high (treeHeader (head76 M))) r.low
  let st := r.stackClaims M (treeHeader (head76 M))
  have size : st.length + 2 ≤ batchShape.J₀ := by unfold st; rw [stack_size]; decide
  have rs := ring_shape rep (treeHeader (head76 M))
  have har := ringPhaseHar batchShape sl st rs size t.s o.sp.s (ringValues t o z tv)
    (geo.laneAt iring) gate ctx M g p ok.1 ok.2
  have eq : ringPhase6 batchShape sl st = Unified.batch 17 sl st := by
    unfold ringPhase6 VerifierProgram.require
    rw [ite_eq_left rs]
    rfl
  rw [eq] at har
  obtain ⟨cl,hv,hr⟩ := Lvm6.Inner4Ary.Node.afterV_of_runsO_bl (lay := layItems [.B,.G 17,.D 32] (geo.laneAt iring)) (M := M) (p := Unified.batch 17 sl st) har ring.pow ring.scalar ring.events
  exact ⟨cl,hv,hr (slice_values rep _) (stack_values rep hz2 hprTv)⟩
attribute [local irreducible] Cost.afterBatch ringPhaseGen Lvm6.Leaf.Dep.ccPreL Unified.opening
end Trial.Entry.Child76.Refine
