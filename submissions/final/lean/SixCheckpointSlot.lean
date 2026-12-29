import SixCheckpointJoin
import SixCheckpointOpening

-- SixCheckpointLayers.lean
section
set_option autoImplicit false
namespace Lvm6.KBB.Six
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open Lvm.E2V Lvm6.K Lvm6.KPack Lvm6.Ride
open Lvm.ASM (εS)
open scoped ENNReal
variable {β:Type} [Finite β] {C:List Ev→Set β} {T:ℝ≥0∞}
def layerShape (h:ℕ) (cl:KClaim E2) (wire:RideOut) (ao:AccOut):Prop :=
  ClaimShapeB h cl∧wire.xpt.length=21∧wire.ry.length=21 ∧
  ao.pt.length=43∧ao.hosts.length=41∧ao.zs.length=7∧ne01 ao.hosts
def riderClaims (rd:Rider β) (ar:E2→AccRider β) (q:β) (wire:RideOut) (ao:AccOut):Prop :=
  wire.wfin=rd.W q wire.γ wire.xpt wire.ry ∧
    ao.leafV=Tree.mle ((ar ao.lam).leaf q (ao.hosts.map some ++ [none,none]) ao.pt) 7 ao.zs
open Classical in
noncomputable def layersSpec (hst:Stable C) (hcard : ∀ hh,(C hh).ncard≤1) (R:β→Prop)
    (rd:Rider β) (ar:E2→AccRider β) (phi:List E2→E2) (SA SB:β→E2)
    (hlam : ∀ l,(ar l).lam=l) (hphi : ∀ l,(ar l).phi=phi)
    (hstart : ∀ l q,(ar l).P q [] []=SA q + l * SB q)
    (I:β→ℕ→ℕ→KeccakState) (h:ℕ) (hh:h + 3=16) (rx ry:List E2) (hry:ry.length=3)
    (cl:KClaim E2) (hs:ClaimShapeB h cl) (hw:cl.weights=firstWeightsXYF rx ry)
    (yA yB:E2) (hb:((1:ℕ):ℝ≥0∞) * errG gC4 4 + T≤εS) :
    Spec (layers phi h rx ry cl yA yB)
      (Doomed C (fun q ↦ ClaimTrueB (statesOfB (I q) 0) h cl∧ZeroOnF (rd.δ q) [] 21 ∧
        yA=SA q∧yB=SB q∧R q))
      (fun out hist ↦ layerShape h out.1 out.2.1 out.2.2 ∧
        Doomed C (fun q ↦ ClaimTrueB (statesOfB (I q) 4) h out.1 ∧
          riderClaims rd ar q out.2.1 out.2.2∧R q) hist) εS 0 T:=by
  simp only [layers,layers6MultiA,bind_assoc,pure_bind]
  refine ((layer0ASpec (T:=0) hst hcard R rd ar SA SB hstart (fun q ↦ statesOfB (I q) 1) h hh rx ry hry
      cl hs hw yA yB errG_c4).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hc,rest⟩ ↦
      ⟨(claimTrueB_round (I q) (by norm_num:0 < 4) h cl).mpr hc,rest⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun a ↦ ?_
  by_cases ha:ClaimShapeB h a.1∧a.2.2.2.2.length=9∧ne01 cl.point∧ne01 ry
  swap
  · exact Spec.dead.mono (fun _ hd ↦ ha ⟨hd.1,hd.2.1,hd.2.2.1⟩) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  let old:=cl.point ++ rhoPowF ++ ry
  let pt25:=a.1.point ++ a.2.2.2.2
  have hp:=hs.1.trans hh
  have hp':=ha.1.1.trans hh
  have hold:old.length=25:=by simp [old,hp,rhoPowF_length,hry]
  have h25:pt25.length=25:=by simp [pt25,hp',ha.2.1]
  let lam:=a.2.2.2.1
  have stepOne:=layerOneSpec (T:=0) hst hcard R rd (ar lam) (fun q ↦ statesOfB (I q) 2) h hh
      a.1 ha.1 old pt25 hold h25 a.2.1 a.2.2.1 errG_c1
  rw [hphi,hlam] at stepOne
  refine (stepOne.mono
    (fun _ hd ↦ Doomed.mono hd.2.2.2 fun q ⟨hc,hz,hk,hr⟩ ↦ ⟨
      (claimTrueB_round (I q) (by norm_num:1 < 4) h a.1).mpr hc,hz,by
        simpa only [old,pt25,List.map_append,List.append_assoc] using hk,hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun b ↦ ?_
  by_cases hb1:ne01 a.1.point∧ClaimShapeB h b.1∧b.2.1.1.length=21∧b.2.1.2.2.length=4 ∧
      b.2.2.2.2.2.1.length=5∧b.2.2.2.2.2.2.length=43
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hb1 ⟨hd.1,hd.2.1,hd.2.2.1,hd.2.2.2.1,hd.2.2.2.2.1,hd.2.2.2.2.2.1⟩)
      (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  let hosts:=old ++ a.1.point
  let leaf:=fun q ↦ (ar lam).leaf q (hosts.map some ++ [none,none]) b.2.2.2.2.2.2
  have hhosts:hosts.length=41:=by simp [hosts,hold,hp']
  have hne:ne01 hosts:=ne01_append.mpr ⟨ne01_append.mpr
    ⟨ne01_append.mpr ⟨ha.2.2.1,rhoPowF_ne01⟩,ha.2.2.2⟩,hb1.1⟩
  refine ((layerTwoSpec (T:=0) hst hcard R (fun q ↦ statesOfB (I q) 3) h b.1 hb1.2.1 rd b.2.1.2.1
      b.2.1.1 b.2.1.2.2 hb1.2.2.2.1 leaf b.2.2.2.2.2.1 hb1.2.2.2.2.1
      b.2.2.1 b.2.2.2.1 b.2.2.2.2.1 errG_c4).mono
    (fun _ hd ↦ Doomed.mono hd.2.2.2.2.2.2 fun q ⟨hc,hk,hr⟩ ↦
      ⟨(claimTrueB_round (I q) (by norm_num:2 < 4) h b.1).mpr hc,hk,hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun c ↦ ?_
  by_cases hc:ClaimShapeB h c.1∧c.2.1.length=9∧c.2.2.2.2.2.2.length=4
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hc ⟨hd.1,hd.2.1,hd.2.2.2.1⟩) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  let y13:=b.2.1.2.2 ++ c.2.1
  have h13:y13.length=13:=by simp [y13,hb1.2.2.2.1,hc.2.1]
  refine ((layerThreeSpec (T:=T) hst hcard R (fun q ↦ statesOfB (I q) 4) h c.1 hc.1 rd b.2.1.2.1 b.2.1.1
      y13 h13 leaf c.2.2.2.2.2.1 c.2.2.2.2.2.2 hc.2.2 c.2.2.1 (c.2.2.2.1 * b.2.2.2.1)
      c.2.2.2.2.1 hb).mono
    (fun _ hd ↦ Doomed.mono hd.2.2.2.2 fun q ⟨htrue,hk,hr⟩ ↦
      ⟨(claimTrueB_round (I q) (by norm_num:3 < 4) h c.1).mpr htrue,hk,hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun fin ↦ ?_
  exact (Spec.ret _).mono (fun _ hd ↦
    ⟨⟨hd.1,hb1.2.2.1,by change (y13 ++ fin.wirePoint).length=21; simp [h13,hd.2.1],
       hb1.2.2.2.2.2,hhosts,hd.2.2.1,hne⟩,
      Doomed.mono hd.2.2.2 fun q ⟨htrue,hriders,hr⟩ ↦ ⟨htrue,hriders.1,hriders.2,hr⟩⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
end Lvm6.KBB.Six
end

-- SixCheckpointSlot.lean
section
set_option autoImplicit false
namespace Lvm6.KBB.Six
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (laneWord inState lane_inState laneWord_inState roundsFrom sbit)
open Lvm.E2V Lvm6.K Lvm6.KPack Lvm6.QK
open Lvm6 (Item rep rnd Op Follows opsOf opsOf_append)
open Lvm.ASM (εS)
open Finset
open scoped ENNReal
section EndB
variable (h:ℕ)
theorem states_input (col:ℕ→K) (m x:ℕ) {j:ℕ} (hj:j < 1600) :
    statesOfB (inState h col) 4 m x j =
      (col (x + 2 ^ h * (25 * (segIndexB m) + j / 64))).toBitVec.getLsbD (j % 64):=by
  show sbit (inState h col (segIndexB m) x) j=_
  rw [sbit,lane_inState _ _ _ _ (by omega)]
  rfl
def sliceMleFB (col:ℕ→K) (a:List E2) (o z:ℕ):E2 :=
  ∑ x∈range (2 ^ h),eqAtF a x * bitF ((col (x + 2 ^ h * o)).toBitVec.getLsbD z)
def GinFB (col:ℕ→K) (claim:KClaim E2) (m x:ℕ):E2 :=
  ∑ j∈range 1600,claim.weights.getD j 0 *
    bitF ((col (x + 2 ^ h * (25 * m + j / 64))).toBitVec.getLsbD (j % 64))
theorem GinFB_eq (col:ℕ→K) (claim:KClaim E2) (m x:ℕ) :
    GinFB h col claim m x = ∑ l∈range 25,∑ z∈range 64,claim.weights.getD (64 * l + z) 0 *
      bitF ((col (x + 2 ^ h * (25 * m + l))).toBitVec.getLsbD z):=by
  rw [GinFB,show 1600=25 * 64 from rfl,sum_range_mulK 25 64]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun z hz ↦ ?_
  have hz':=Finset.mem_range.1 hz
  rw [show (64 * l + z) / 64=l by omega,show (64 * l + z) % 64=z by omega]
def segmentWeight (p:List E2) (m:ℕ):E2 :=
  if m < 4 then eqAtF p m else if m < 6 then eqAtF p m + eqAtF p (m + 2) else 0
def slotWtB (rseg w:List E2) (o z:ℕ):E2 :=
  if o < 150∧z < 64 then segmentWeight rseg (o / 25) * w.getD (64 * (o % 25) + z) 0 else 0
def SlotTrue6 (col:ℕ→K) (a rs w:List E2) (v:E2):Prop :=
  ∑ z∈range 64,∑ o∈range 150,slotWtB rs w o z * sliceMleFB h col a o z=v
theorem weighted_segments (p:List E2) (v:ℕ→E2) :
    ∑ m∈range 8,eqAtF p m * v (segIndexB m) = ∑ m∈range 6,segmentWeight p m * v m:=by
  rw [sum_padded,show 6=4 + 2 by decide,Finset.sum_range_add]
  have hfour : ∑ m∈range 4,segmentWeight p m * v m = ∑ m∈range 4,eqAtF p m * v m :=
    Finset.sum_congr rfl fun m hm ↦ by simp [segmentWeight,Finset.mem_range.mp hm]
  rw [hfour]
  simp [Finset.sum_range_succ,segmentWeight,add_assoc]
theorem slotSum_eq (col:ℕ→K) (claim:KClaim E2) (hshape:ClaimShapeB h claim) :
    ∑ z∈range 64,∑ o∈range 150,slotWtB (claim.point.drop h) claim.weights o z *
        sliceMleFB h col (claim.point.take h) o z =
      claimSumB (statesOfB (inState h col) 4) h claim.point claim.weights:=by
  let v:=fun m ↦ ∑ x∈range (2 ^ h),eqAtF (claim.point.take h) x * GinFB h col claim m x
  have ha:(claim.point.take h).length=h:=by simp [hshape.1]
  rw [claimSumB,show 2 ^ (h + 3)=8 * 2 ^ h by rw [pow_add]; ring,sum_range_mulK 8 (2 ^ h)]
  have logical : ∀ m∈range 8,∑ x∈range (2 ^ h),eqAtF claim.point (2 ^ h * m + x) *
      ∑ j∈range 1600,claim.weights.getD j 0 * bitF (statesOfB (inState h col) 4
        ((2 ^ h * m + x) / 2 ^ h) ((2 ^ h * m + x) % 2 ^ h) j) =
      eqAtF (claim.point.drop h) m * v (segIndexB m):=by
    intro m hm
    have hR : ∀ x∈range (2 ^ h),
        eqAtF claim.point (2 ^ h * m + x) *
          ∑ j∈range 1600,claim.weights.getD j 0 *
            bitF (statesOfB (inState h col) 4 ((2 ^ h * m + x) / 2 ^ h) ((2 ^ h * m + x) % 2 ^ h) j) =
        eqAtF (claim.point.drop h) m * (eqAtF (claim.point.take h) x * GinFB h col claim (segIndexB m) x):=by
      intro x hx
      have hx':=Finset.mem_range.1 hx
      have hd:(2 ^ h * m + x) / 2 ^ h=m:=by
        rw [Nat.add_comm,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt hx',zero_add]
      have hmod:(2 ^ h * m + x) % 2 ^ h=x:=by
        rw [Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx']
      conv_lhs => rw [← List.take_append_drop h claim.point]
      rw [eqAtF_append,ha,hd,eqAtF_mod (claim.point.take h),ha,hmod]
      have hGin : ∑ j∈range 1600,claim.weights.getD j 0 *
          bitF (statesOfB (inState h col) 4 m x j)=GinFB h col claim (segIndexB m) x :=
        Finset.sum_congr rfl fun j hj ↦ by rw [states_input h col m x (Finset.mem_range.1 hj)]
      rw [hGin]
      ring
    exact (Finset.sum_congr rfl hR).trans (Finset.mul_sum ..).symm
  rw [Finset.sum_congr rfl logical,weighted_segments,Finset.sum_comm,show 150=6 * 25 by decide,
    sum_range_mulK 6 25]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  symm
  simp only [v,GinFB_eq,sliceMleFB,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z hz ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  have hml:=Finset.mem_range.mp hm
  have hll:=Finset.mem_range.mp hl
  have hzl:=Finset.mem_range.mp hz
  rw [slotWtB,ite_eq_left (show 25 * m + l < 150∧z < 64 by omega),
    show (25 * m + l) / 25=m by omega,show (25 * m + l) % 25=l by omega]
  ring
end EndB
end Lvm6.KBB.Six
end
