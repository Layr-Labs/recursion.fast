import SixCheckpointJoin

set_option autoImplicit false

namespace Lvm6.KBB.Six

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open Lvm.E2V Lvm6.K Lvm6.KPack Lvm6.Ride
open Lvm.ASM (εS)
open scoped ENNReal

variable {β : Type} [Finite β] {C : List Ev → Set β} {T : ℝ≥0∞}

def layerShape (h : ℕ) (cl : KClaim E2) (wire : RideOut) (ao : AccOut) : Prop :=
  ClaimShapeB h cl ∧ wire.xpt.length = 21 ∧ wire.ry.length = 21 ∧
  ao.pt.length = 43 ∧ ao.hosts.length = 41 ∧ ao.zs.length = 7 ∧ ne01 ao.hosts

def riderClaims (rd : Rider β) (ar : E2 → AccRider β) (q : β) (wire : RideOut) (ao : AccOut) : Prop :=
  wire.wfin = rd.W q wire.γ wire.xpt wire.ry ∧
    ao.leafV = Tree.mle ((ar ao.lam).leaf q (ao.hosts.map some ++ [none, none]) ao.pt) 7 ao.zs

open Classical in
noncomputable def layersSpec (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1) (R : β → Prop)
    (rd : Rider β) (ar : E2 → AccRider β) (phi : List E2 → E2) (SA SB : β → E2)
    (hlam : ∀ l, (ar l).lam = l) (hphi : ∀ l, (ar l).phi = phi)
    (hstart : ∀ l q, (ar l).P q [] [] = SA q + l * SB q)
    (I : β → ℕ → ℕ → KeccakState) (h : ℕ) (hh : h + 3 = 16) (rx ry : List E2) (hry : ry.length = 3)
    (cl : KClaim E2) (hs : ClaimShapeB h cl) (hw : cl.weights = firstWeightsXYF rx ry)
    (yA yB : E2) (hb : ((1 : ℕ) : ℝ≥0∞) * errG gC4 4 + T ≤ εS) :
    Spec (layers phi h rx ry cl yA yB)
      (Doomed C (fun q ↦ ClaimTrueB (statesOfB (I q) 0) h cl ∧ ZeroOnF (rd.δ q) [] 21 ∧
        yA = SA q ∧ yB = SB q ∧ R q))
      (fun out hist ↦ layerShape h out.1 out.2.1 out.2.2 ∧
        Doomed C (fun q ↦ ClaimTrueB (statesOfB (I q) 4) h out.1 ∧
          riderClaims rd ar q out.2.1 out.2.2 ∧ R q) hist) εS 0 T := by
  simp only [layers, layers6MultiA, bind_assoc, pure_bind]
  refine ((layer0ASpec (T := 0) hst hcard R rd ar SA SB hstart (fun q ↦ statesOfB (I q) 1) h hh rx ry hry
      cl hs hw yA yB errG_c4).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hc, rest⟩ ↦
      ⟨(claimTrueB_round (I q) (by norm_num : 0 < 4) h cl).mpr hc, rest⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun a ↦ ?_
  by_cases ha : ClaimShapeB h a.1 ∧ a.2.2.2.2.length = 9 ∧ ne01 cl.point ∧ ne01 ry
  swap
  · exact Spec.dead.mono (fun _ hd ↦ ha ⟨hd.1,hd.2.1,hd.2.2.1⟩) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  let old := cl.point ++ rhoPowF ++ ry
  let pt25 := a.1.point ++ a.2.2.2.2
  have hp := hs.1.trans hh
  have hp' := ha.1.1.trans hh
  have hold : old.length = 25 := by simp [old, hp, rhoPowF_length, hry]
  have h25 : pt25.length = 25 := by simp [pt25, hp', ha.2.1]
  let lam := a.2.2.2.1
  have stepOne := layerOneSpec (T := 0) hst hcard R rd (ar lam) (fun q ↦ statesOfB (I q) 2) h hh
      a.1 ha.1 old pt25 hold h25 a.2.1 a.2.2.1 errG_c1
  rw [hphi, hlam] at stepOne
  refine (stepOne.mono
    (fun _ hd ↦ Doomed.mono hd.2.2.2 fun q ⟨hc, hz, hk, hr⟩ ↦ ⟨
      (claimTrueB_round (I q) (by norm_num : 1 < 4) h a.1).mpr hc, hz, by
        simpa only [old, pt25, List.map_append, List.append_assoc] using hk, hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun b ↦ ?_
  by_cases hb1 : ne01 a.1.point ∧ ClaimShapeB h b.1 ∧ b.2.1.1.length = 21 ∧ b.2.1.2.2.length = 4 ∧
      b.2.2.2.2.2.1.length = 5 ∧ b.2.2.2.2.2.2.length = 43
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hb1 ⟨hd.1,hd.2.1,hd.2.2.1,hd.2.2.2.1,hd.2.2.2.2.1,hd.2.2.2.2.2.1⟩)
      (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  let hosts := old ++ a.1.point
  let leaf := fun q ↦ (ar lam).leaf q (hosts.map some ++ [none, none]) b.2.2.2.2.2.2
  have hhosts : hosts.length = 41 := by simp [hosts, hold, hp']
  have hne : ne01 hosts := ne01_append.mpr ⟨ne01_append.mpr
    ⟨ne01_append.mpr ⟨ha.2.2.1, rhoPowF_ne01⟩, ha.2.2.2⟩, hb1.1⟩
  refine ((layerTwoSpec (T := 0) hst hcard R (fun q ↦ statesOfB (I q) 3) h b.1 hb1.2.1 rd b.2.1.2.1
      b.2.1.1 b.2.1.2.2 hb1.2.2.2.1 leaf b.2.2.2.2.2.1 hb1.2.2.2.2.1
      b.2.2.1 b.2.2.2.1 b.2.2.2.2.1 errG_c4).mono
    (fun _ hd ↦ Doomed.mono hd.2.2.2.2.2.2 fun q ⟨hc, hk, hr⟩ ↦
      ⟨(claimTrueB_round (I q) (by norm_num : 2 < 4) h b.1).mpr hc, hk, hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun c ↦ ?_
  by_cases hc : ClaimShapeB h c.1 ∧ c.2.1.length = 9 ∧ c.2.2.2.2.2.1.length = 6 ∧ c.2.2.2.2.2.2.length = 4
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hc ⟨hd.1,hd.2.1,hd.2.2.1,hd.2.2.2.1⟩) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  let y13 := b.2.1.2.2 ++ c.2.1
  have h13 : y13.length = 13 := by simp [y13, hb1.2.2.2.1, hc.2.1]
  refine ((layerThreeSpec (T := T) hst hcard R (fun q ↦ statesOfB (I q) 4) h c.1 hc.1 rd b.2.1.2.1 b.2.1.1
      y13 h13 leaf c.2.2.2.2.2.1 c.2.2.2.2.2.2 hc.2.2.1 hc.2.2.2 c.2.2.1 (c.2.2.2.1 * b.2.2.2.1)
      c.2.2.2.2.1 hb).mono
    (fun _ hd ↦ Doomed.mono hd.2.2.2.2 fun q ⟨htrue, hk, hr⟩ ↦
      ⟨(claimTrueB_round (I q) (by norm_num : 3 < 4) h c.1).mpr htrue, hk, hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun fin ↦ ?_
  exact (Spec.ret _).mono (fun _ hd ↦
    ⟨⟨hd.1, hb1.2.2.1, by change (y13 ++ fin.wirePoint).length = 21; simp [h13,hd.2.1],
       hb1.2.2.2.2.2,hhosts,hd.2.2.1,hne⟩,
      Doomed.mono hd.2.2.2 fun q ⟨htrue,hriders,hr⟩ ↦ ⟨htrue,hriders.1,hriders.2,hr⟩⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl

end Lvm6.KBB.Six
