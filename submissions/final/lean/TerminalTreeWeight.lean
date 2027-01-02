import SparsePack014
import TerminalNodeWeight
section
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
end
section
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
attribute [local irreducible] layLeaf4 layPure4
variable {M : Mem} {t : TreeOutC} {o : PureOutE} {r : Results}
theorem stack_ma (rep : Matches M t o r) (y : Hdr4) :
    ∀ c ∈ r.stackClaims M y, c.Multiaffine 22 := by
  intro c hc
  simp only [Results.stackClaims,claims,List.mem_append,List.mem_map] at hc
  rcases hc with (h | ⟨d,hd,rfl⟩) | ⟨d,hd,rfl⟩
  · simp only [commitClaims,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl <;> exact multiaffine_eqPt22 _ (by simp [draws]) _
  · exact extend_multiaffine 21 true d (treeCols4_multiaffine y.h r.tree rep.treeShape.1 d hd)
  · apply extend_multiaffine
    rcases hd with h | h
    · exact spClaims4_multiaffine rep.spongeShape rep.linkShape.2.1 d h
    · simp only [ty2Claims4At,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl | rfl <;>
        exact reg2Claim4_multiaffine layLeaf4 layPure4 true _ r.typed.ry _
theorem batch_ma (rep : Matches M t o r) (y : Hdr4) {rp : RingPhC} {cl : StackClaim6}
    (ring : RingPhRep (slices (r.high y) r.low) (r.stackClaims M y) M rp cl) :
    cl.Multiaffine 22 := by
  rw [ring.1]
  exact (Lvm6.multiaffine_iff_mle 22 _).mpr
    (claimOf6_mle 22 _ _ _ (ring_shape rep y).2.2.1 rfl
      fun d hd => (Lvm6.multiaffine_iff_mle 22 d).mp (stack_ma rep y d hd))
theorem restrict_ok (b : Bool) {c : Ctx} {x : List C2} (hx : x.length = 22)
    {gate : Cell} {s : C2} (g : gate.val M = 1)
    (hs : ev2 M s = eqPt [Unified.bit b] ((x.map (ev2 M)).drop 21))
    {gs : List (List C2 → Cell → BM (List C2))} {cs : List (List Lvm6.Ring.Claim)}
    (rep : List.Forall₂ (fun G ds => ClaimsAtN 21 (fun M' => M' = M) ds G) gs cs) :
    HsA c M (restrictHalf s gs x gate) fun ws =>
      ws.map (ev2 M) = (cs.flatten.map (extendClaim 21 b)).map fun d => d.1 (x.map (ev2 M)) := by
  unfold restrictHalf
  refine hsA_bind (hsA_of_hs (hs_g2Zero _)) fun z hz =>
    hsA_bind (hsA_mapClaimsMulti (M := M) (n := 21) (Pre := fun M' => M' = M) rfl (x.take 21) (by simp [hx]) g rep) fun vals hv =>
    hsA_of_hs (hs_mono (hs2_mapB _ (fun w => ev2 M w * ev2 M s) _
      (fun w _ => hs_mono (hs2_mul w s z) fun a ha => by rw [ha,Lvm6.QC.ev2_of_zero hz,add_zero]))
        fun ws hw => ?_)
  have he := congrArg (List.map (fun v => v * ev2 M s)) hv
  simp only [List.map_map,Function.comp_def,List.map_take] at he
  rw [hw,he,hs,List.map_map]
  rfl
theorem selector {z : C2} {x : List C2} (hz : ev2 M z = 0) (hx : x.length = 22) :
    ev2 M (x.getD 21 z) = eqPt [Unified.bit true] ((x.map (ev2 M)).drop 21) ∧
    1 + ev2 M (x.getD 21 z) = eqPt [Unified.bit false] ((x.map (ev2 M)).drop 21) := by
  have n : (x.map (ev2 M)).length = 22 := by simp [hx]
  rw [Lvm6.QC.ev2_getD hz,List.drop_eq_getElem_cons (by omega : 21 < (x.map (ev2 M)).length),
    List.drop_eq_nil_of_le (by omega : (x.map (ev2 M)).length ≤ 21+1),
    List.getD_eq_getElem _ _ (by omega)]
  simp [eqPt,Unified.bit,CharTwo.add_self_eq_zero]
end Packed674.Unified.Terminal
end
section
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
end
