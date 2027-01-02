import FourCheckpointReflection

set_option autoImplicit false

namespace Lvm6.KBB.Four

open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.KeccakGkr
open Lvm.E2V Lvm.E2T Lvm6.K Lvm6.KPack Lvm6.Ride Lvm6.SPB
open Lvm.ASM (εS)
open scoped ENNReal

abbrev CoreOut := Boundary × RideOut × AccOut

def layers (phi : List E2 → E2) (s : Start) (ya yb : E2) : VerifierProgram CoreOut := do
  let a ← firstLayer s ya yb
  let one := firstBoundary s a
  let b ← secondLayer phi a.point (one.value + segmentIota a.point one.weights.forward 2)
    a.tail.carry a.scale a.lam (a.point ++ a.positions)
  let two := cycleBoundary false one.weights b.1
  let c ← thirdLayer b.1.point (two.value + segmentIota b.1.point two.weights.forward 1)
    b.2.2.1 b.2.2.2.2.1 b.2.2.2.2.2.1
  let three := crossBoundary two.weights.forward two.weights.backward (fun _ ↦ 1) c.1
  let d ← lastLayer c.1.point (three.value + segmentIota c.1.point three.weights.forward 0)
    c.2.2.1 (c.2.2.2.1*b.2.2.2.1) c.2.2.2.2.1 c.2.2.2.2.2.1 c.2.2.2.2.2.2
  pure (cycleBoundary true three.weights d.claim,
    ⟨b.2.1.1,b.2.1.2.1,(b.2.1.2.2 ++ c.2.1) ++ d.wirePoint,d.wireValue⟩,
    ⟨a.lam,(s.point ++ s.mask) ++ a.point,b.2.2.2.2.2.2,d.leafPoint,d.leafValue⟩)

def CoreShape (o : CoreOut) : Prop :=
  o.1.point.length = 16 ∧ o.2.1.xpt.length = 21 ∧ o.2.1.ry.length = 21 ∧
  o.2.2.pt.length = 43 ∧ o.2.2.hosts.length = 41 ∧ o.2.2.zs.length = 7 ∧ ne01 o.2.2.hosts

variable {β : Type} [Finite β] {C : List Ev → Set β}

open Classical in
noncomputable def layersSpec (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1) (R : β → Prop)
    (rd : Rider β) (ar : E2 → AccRider β) (phi : List E2 → E2) (SA SB : β → E2)
    (hlam : ∀ l, (ar l).lam = l) (hphi : ∀ l, (ar l).phi = phi)
    (hstart : ∀ l q, (ar l).P q [] [] = SA q + l * SB q)
    (s : Start) (hs : s.Shape) (stk : β → Stack) (ya yb : E2) :
    Spec (layers phi s ya yb)
      (Doomed C (fun q ↦ s.holds (stk q) ∧ ZeroOnF (rd.δ q) [] 21 ∧ ya = SA q ∧ yb = SB q ∧ R q))
      (fun o hist ↦ CoreShape o ∧ Doomed C (fun q ↦ o.1.CycleHolds true 0 (logicalStack (stk q)) ∧
        Six.riderClaims rd ar q o.2.1 o.2.2 ∧ R q) hist) εS 0 0 := by
  let col := fun q ↦ logicalStack (stk q)
  unfold layers
  refine (firstLayerSpec hst hcard R rd ar SA SB hstart s hs stk ya yb).bind' fun a ↦ ?_
  by_cases ha : a.point.length = 16 ∧ a.positions.length = 9 ∧ a.tail.sent.length = 6
  swap
  · exact Spec.dead.mono (fun _ h ↦ ha ⟨h.1,h.2.1,h.2.2.1⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  let one := firstBoundary s a
  let old := s.point ++ s.mask
  let pt25 := a.point ++ a.positions
  have hold : old.length = 25 := by simp [old, hs.2.2.2.1, hs.2.2.2.2.1]
  have h25 : pt25.length = 25 := by simp [pt25,ha.1,ha.2.1]
  have step1 := secondLayerSpec (T := 0) hst hcard R rd (ar a.lam) a.point ha.1
    (one.value + segmentIota a.point one.weights.forward 2)
    (fun q ↦ cycleHost false (col q) one.weights a.point 2)
    (fun q ↦ cycleTablesA false (col q) 2) (fun q ↦ cycleTablesB false (col q) one.weights 2)
    (cycleFamily false col one.weights a.point ha.1 2)
    (fun q p hp ↦ cycleBridge false (col q) one.weights a.point p 2 ha.1 hp)
    old pt25 hold h25 a.tail.carry a.scale errG_c1
  rw [hphi,hlam] at step1
  refine (step1.mono (fun _ hd ↦ Doomed.mono hd.2.2.2 fun q ⟨h,hz,hk,hr⟩ ↦
    ⟨firstReflect s a (stk q) _ (by simpa only [old,pt25,List.map_append] using hk)
      (cycleInitialReflect one ha.1 (by decide : 2 < 6) h),hz,hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun b ↦ ?_
  by_cases hb : ne01 a.point ∧ b.1.point.length = 16 ∧ b.2.1.1.length = 21 ∧
      b.2.1.2.2.length = 4 ∧ b.2.2.2.2.2.1.length = 5 ∧ b.2.2.2.2.2.2.length = 43
  swap
  · exact Spec.dead.mono (fun _ h ↦ hb ⟨h.1,h.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.1⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  let two := cycleBoundary false one.weights b.1
  let hosts := old ++ a.point
  have hh : hosts.length = 41 := by simp [hosts,hold,ha.1]
  have hn : ne01 hosts := ne01_append.mpr ⟨ne01_append.mpr ⟨hs.2.2.2.2.2.1,hs.2.2.2.2.2.2⟩,hb.1⟩
  let leaf := fun q ↦ (ar a.lam).leaf q (hosts.map some ++ [none,none]) b.2.2.2.2.2.2
  refine ((thirdLayerSpec (T := 0) hst hcard R b.1.point hb.2.1
    (two.value + segmentIota b.1.point two.weights.forward 1)
    (fun q ↦ crossHost (col q) two.weights b.1.point) (fun q ↦ crossTablesA (col q))
    (fun q ↦ crossTablesB (col q) two.weights) (crossFamily col two.weights b.1.point hb.2.1)
    (fun q p hp ↦ crossBridge (col q) two.weights b.1.point p hb.2.1 hp)
    rd b.2.1.2.1 b.2.1.1 b.2.1.2.2 hb.2.2.2.1 leaf b.2.2.2.2.2.1 hb.2.2.2.2.1
    b.2.2.1 b.2.2.2.1 b.2.2.2.2.1 (pivot_budget (by decide))).mono
    (fun _ hd ↦ Doomed.mono hd.2.2.2.2.2.2.2.2 fun q ⟨h,hk,hr⟩ ↦
      ⟨cycleReflect false (col q) 2 one.weights b.1 hb.2.1 (crossInitialReflect two hb.2.1 h),hk,hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun c ↦ ?_
  by_cases hc : c.1.point.length = 16 ∧ c.2.1.length = 9 ∧ c.2.2.2.2.2.1.length = 6 ∧ c.2.2.2.2.2.2.length = 4
  swap
  · exact Spec.dead.mono (fun _ h ↦ hc ⟨h.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  let three := crossBoundary two.weights.forward two.weights.backward (fun _ ↦ 1) c.1
  let y13 := b.2.1.2.2 ++ c.2.1
  have h13 : y13.length = 13 := by simp [y13,hb.2.2.2.1,hc.2.1]
  refine ((lastLayerSpec (T := 0) hst hcard R c.1.point hc.1
    (three.value + segmentIota c.1.point three.weights.forward 0)
    (fun q ↦ cycleHost true (col q) three.weights c.1.point 0)
    (fun q ↦ cycleTablesA true (col q) 0) (fun q ↦ cycleTablesB true (col q) three.weights 0)
    (cycleFamily true col three.weights c.1.point hc.1 0)
    (fun q p hp ↦ cycleBridge true (col q) three.weights c.1.point p 0 hc.1 hp)
    rd b.2.1.2.1 b.2.1.1 y13 h13 leaf c.2.2.2.2.2.1 c.2.2.2.2.2.2 hc.2.2.1 hc.2.2.2
    c.2.2.1 (c.2.2.2.1*b.2.2.2.1) c.2.2.2.2.1 (pivot_budget (by decide))).mono
    (fun _ hd ↦ Doomed.mono hd.2.2.2.2.2.2 fun q ⟨h,hk,hr⟩ ↦
      ⟨crossReflect (col q) two.weights c.1 (cycleInitialReflect three hc.1 (by decide : 0 < 6) h),hk,hr⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun d ↦ ?_
  exact (Spec.ret _).mono (fun _ hd ↦
    ⟨⟨hd.1,hb.2.2.1,by change (y13 ++ d.wirePoint).length = 21; simp [h13,hd.2.2.2.1],
       hb.2.2.2.2.2,hh,hd.2.2.2.2.1,hn⟩,
      Doomed.mono hd.2.2.2.2.2.2 fun q ⟨h,hw,hr⟩ ↦
        ⟨⟨hd.2.2.2.2.2.1,cycleReflect true (col q) 0 three.weights d.claim hd.1 h⟩,hw.1,hw.2,hr⟩⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl

end Lvm6.KBB.Four
