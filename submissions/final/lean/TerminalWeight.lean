import TerminalSelect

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
open Cost (geo restrictHalf)
variable {M : Mem} {t : TreeOutC} {o : PureOutE} {r : Results} {rp : RingPhC}
  {ctx : Ctx} {z one : C2} {cl : StackClaim6}

theorem first_draws : geo.drawsIn 1 2 = (List.range 44).map (fun j => ld2 (geo.laneAt 1 + 9 * j)) := by
  rfl
attribute [local irreducible] geo layLeaf4 layPure4 treeGenerators nodeGenerators

def pointWeight (t : TreeOutC) (o : PureOutE) (z one : C2) (rp : RingPhC)
    (x : List C2) (g : Cell) : BM C2 := do
  let top := x.getD 21 z
  let bot ← g2Add one top
  let y ← eqClaimG ((geo.drawsIn 1 2).take 22) x g
  let y' ← eqClaimG ((geo.drawsIn 1 2).drop 22) x g
  let rt ← ringClaimG 22 (t.pt.take 21 ++ [one]) rp.ft rp.gt x g
  let rs ← ringClaimG 22 (((o.sp.pt ++ bitC z one 0 2).take 21) ++ [z]) rp.fs rp.gs x g
  let tree ← restrictHalf top (treeGenerators t z one) x g
  let node ← restrictHalf bot (nodeGenerators o z one) x g
  QC.hornerG z rp.lam (placeC rt rs ([y,y'] ++ tree ++ node))

theorem ring_cell {a : SliceClaim} {p f g : List C2} (n : a.pt.length = 22)
    (e : p.map (ev2 M) = a.pt) :
    ClaimAt (fun M' => M' = M) (ringOf a (f.map (ev2 M)) (g.map (ev2 M))) (ringClaimG 22 p f g) := by
  unfold ringOf
  rw [n]
  exact ringClaim_ok _ _ _ _ _ _ _ _ _ fun M' h => by rw [h]; exact ⟨e,rfl,rfl⟩

theorem horner_weight (hz : ev2 M z = 0) (lam : C2) (x : List E2)
    {cells : List C2} {cs : List StackClaim6}
    (eq : cells.map (ev2 M) = cs.map (fun d => d.1 x)) :
    HsA ctx M (QC.hornerG z lam cells) fun w => ev2 M w = (Lvm6.Ring.batch (ev2 M lam) cs).1 x := by
  refine hsA_of_hs (hs_mono (hs_hornerG (FE2.toE2_injective hz) lam cells) fun w hw => ?_)
  have hd := dotF_powersF (ev2 M lam) (cs.map fun d => d.1 x)
  rw [List.length_map] at hd
  show FE2.toE2 (w.val M) = dotF (powersF (ev2 M lam) cs.length) (cs.map fun d => d.1 x)
  rw [hw,toE2_polyEvalF,hd,← eq,← QC.map_ev2]
  rfl

theorem point_weight (y : Hdr4) (rep : Matches M t o r)
    (guard : guardInner4All = true) (ks : ksRegAffInner4B = true)
    (mode : ev2 M o.isB2 = 1) (hz : ev2 M z = 0) (hone : ev2 M one = 1)
    (ring : RingPhRep (slices (r.high y) r.low) (r.stackClaims M y) M rp cl)
    {x : List C2} (hx : x.length = 22) {gate : Cell} (hg : gate.val M = 1) :
    HsA ctx M (pointWeight t o z one rp x gate) fun w => ev2 M w = cl.1 (x.map (ev2 M)) := by
  have e0 : (geo.drawsIn 1 2).map (ev2 M) = draws M (geo.laneAt 1) 44 := by
    rw [first_draws,List.map_map]; rfl
  have eq1 := eqClaim_ok (fun M' => M' = M) ((geo.drawsIn 1 2).take 22)
    ((draws M (geo.laneAt 1) 44).take 22) 0 (fun _ h => by rw [h,List.map_take,e0])
  have eq2 := eqClaim_ok (fun M' => M' = M) ((geo.drawsIn 1 2).drop 22)
    ((draws M (geo.laneAt 1) 44).drop 22) 0 (fun _ h => by rw [h,List.map_drop,e0])
  have ts : (t.pt.take 21 ++ [one]).map (ev2 M) = (extendSlice true (r.high y).1).pt := by
    rw [List.map_append,List.map_take,rep.tree.2.2.2.2.1,List.map_cons,List.map_nil,hone]
    rfl
  have ss : ((o.sp.pt ++ bitC z one 0 2).take 21 ++ [z]).map (ev2 M) = (extendSlice false r.low.1).pt := by
    rw [List.map_append,List.map_take,List.map_append,rep.sponge.2.2.2.2.1,
      QC.bitC_map hz hone,List.map_cons,List.map_nil,hz]
    have n : (r.sponge.2.2.2.pt ++ [0,0]).length = 21 := by simp [rep.spongeShape.2.2.2.2.2.2.1]
    rw [show bitsF 0 2 = ([0,0] : List E2) by simp [bitsF],List.take_of_length_le (le_of_eq n)]
    rfl
  have len := (ring_shape rep y).2.2.1
  have tr := ring_cell (f := rp.ft) (g := rp.gt) (len _ (by simp [slices])) ts
  have sp := ring_cell (f := rp.fs) (g := rp.gs) (len _ (by simp [slices])) ss
  obtain ⟨high,low⟩ := selector hz hx
  unfold pointWeight
  refine hsA_bind (hsA_of_hs (hs2_add one _)) fun bot hb =>
    hsA_bind (eq1 ctx M rfl x gate hg) fun u hu =>
    hsA_bind (eq2 ctx M rfl x gate hg) fun v hv =>
    hsA_bind (tr ctx M rfl x gate hg) fun rt hrt =>
    hsA_bind (sp ctx M rfl x gate hg) fun rs hrs =>
    hsA_bind (restrict_ok true hx hg high (treeGenerators_ok hz hone rep y)) fun tree ht =>
    hsA_bind (restrict_ok false hx hg (hb.trans (by rw [hone,low]))
      (nodeGenerators_ok hz hone guard ks mode rep)) fun node hn => ?_
  rw [ring.1]
  apply horner_weight hz
  rw [map_placeRing,map_placeC,hrt,hrs]
  simp only [slices,List.getD_cons_zero,List.getD_cons_succ,Results.stackClaims,claims,
    List.map_append,ht,hn,treeParts_eq,nodeParts_eq,commitClaims,List.map_cons,List.map_nil,
    hu,hv,Results.high]

end Packed674.Unified.Terminal
