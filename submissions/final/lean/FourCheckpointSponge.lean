import FourCheckpointExits
import SixCheckpointSponge

section
-- FourCheckpointCore
section
-- FourCheckpointReflection
set_option autoImplicit false

namespace Lvm6.KBB.Four

open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open Lvm.E2V Lvm.E2T Lvm6.SPB Lvm6.KsH Finset

def expectedValue {n : ℕ} (p : PivotOut) (a b : Fin n → E2) : E2 :=
  (∑ i, values p.sent i * b i) + ∑ i, a i * p.beta^(i.val+1)

theorem firstReflect (s : Start) (o : FirstOut) (q : Stack) (rider : E2)
    (carry : o.tail.carry = rider) (host : (firstBoundary s o).CrossHolds false 3 (logicalStack q)) :
    PivotHolds o.tail (posA s q o.point o.positions) (posB s q o.point o.positions) rider := by
  let v := expectedValue o.tail (posA s q o.point o.positions) (posB s q o.point o.positions)
  let reval : FirstOut := {o with tail := {o.tail with value := v}}
  have truth : PivotHolds reval.tail (posA s q reval.point reval.positions)
      (posB s q reval.point reval.positions) rider := ⟨carry,rfl⟩
  have known := (firstBoundaryHolds s reval q rider truth).2
  dsimp only [Boundary.CrossHolds,firstBoundary,crossBoundary,reval] at host known
  exact ⟨carry, add_right_cancel (host.trans known.symm)⟩

def PositionExit.expected {n : ℕ} (out : PositionExit) (a b : List E2 → Fin n → ℕ → E2) : E2 :=
  expectedValue out.tail (fun i ↦ aMle (a out.point i) 0 out.positions)
    (fun i ↦ aMle (b out.point i) 0 out.positions)

def PositionExit.revalue (out : PositionExit) (v : E2) : PositionExit :=
  {out with tail := {out.tail with value := v}}

theorem PositionExit.revalue_holds {n : ℕ} (out : PositionExit) (a b : List E2 → Fin n → ℕ → E2) :
    (out.revalue (out.expected a b)).Holds a b := rfl

theorem cycleReflect (last : Bool) (col : Stack) (off : ℕ) (w : Weights) (out : PositionExit)
    (hp : out.point.length = 16) (host : (cycleBoundary last w out).CycleHolds last off col) :
    out.Holds (cycleTablesA last col off) (cycleTablesB last col w off) := by
  let a := cycleTablesA last col off
  let b := cycleTablesB last col w off
  let o := out.revalue (out.expected a b)
  have known := cycleBoundaryHolds last col off w o hp (out.revalue_holds a b)
  dsimp only [Boundary.CycleHolds,cycleBoundary,o,PositionExit.revalue] at host known
  exact add_right_cancel (add_right_cancel (host.trans known.symm))

theorem crossReflect (col : Stack) (w : Weights) (out : PositionExit)
    (host : (crossBoundary w.forward w.backward (fun _ ↦ 1) out).CrossHolds true 1 col) :
    out.Holds (crossTablesA col) (crossTablesB col w) := by
  let a := crossTablesA col
  let b := crossTablesB col w
  let o := out.revalue (out.expected a b)
  have known := crossBoundaryHolds col w o (out.revalue_holds a b)
  dsimp only [Boundary.CrossHolds,crossBoundary,o,PositionExit.revalue] at host known
  exact add_right_cancel (host.trans known.symm)

theorem cycleInitialReflect (x : Boundary) {last : Bool} {off : ℕ} {col : Stack}
    (hp : x.point.length = 16) (ho : off < 6)
    (h : x.value + segmentIota x.point x.weights.forward off = cycleHost last col x.weights x.point off []) :
    x.CrossHolds last (off+1) col := by
  have eq := cycleStart last col x.weights x.point hp off ho
  rw [← h, add_assoc, CharTwo.add_self_eq_zero, add_zero] at eq
  exact eq

theorem crossInitialReflect (x : Boundary) {col : Stack} (hp : x.point.length = 16)
    (h : x.value + segmentIota x.point x.weights.forward 1 = crossHost col x.weights x.point []) :
    x.CycleHolds false 2 col := by
  have eq := crossStart col x.weights x.point hp
  rw [← h, add_assoc, CharTwo.add_self_eq_zero, add_zero] at eq
  exact eq

end Lvm6.KBB.Four

end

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
  by_cases hc : c.1.point.length = 16 ∧ c.2.1.length = 9 ∧ c.2.2.2.2.2.2.length = 4
  swap
  · exact Spec.dead.mono (fun _ h ↦ hc ⟨h.1,h.2.2.2.1,h.2.2.2.2.2.1⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  let three := crossBoundary two.weights.forward two.weights.backward (fun _ ↦ 1) c.1
  let y13 := b.2.1.2.2 ++ c.2.1
  have h13 : y13.length = 13 := by simp [y13,hb.2.2.2.1,hc.2.1]
  refine ((lastLayerSpec (T := 0) hst hcard R c.1.point hc.1
    (three.value + segmentIota c.1.point three.weights.forward 0)
    (fun q ↦ cycleHost true (col q) three.weights c.1.point 0)
    (fun q ↦ cycleTablesA true (col q) 0) (fun q ↦ cycleTablesB true (col q) three.weights 0)
    (cycleFamily true col three.weights c.1.point hc.1 0)
    (fun q p hp ↦ cycleBridge true (col q) three.weights c.1.point p 0 hc.1 hp)
    rd b.2.1.2.1 b.2.1.1 y13 h13 leaf c.2.2.2.2.2.1 c.2.2.2.2.2.2 hc.2.2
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

end

set_option autoImplicit false

namespace Lvm6.KBB.Four

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front Lvm.E2V Lvm6.K Lvm6.Ride Lvm6.PhB Lvm6.Ty Lvm6.SPB Lvm6.KsH
open Lvm.ASM (εS)
open scoped ENNReal

def caller (phi : List E2 → E2) (ya yb : E2) : VerifierProgram CoreOut :=
  starter >>= fun s ↦ layers phi s ya yb

def sponge (Ti : TInst6) (ya yb : E2) : VerifierProgram (CoreOut × List E2) := do
  let o ← caller (phiAcc Ti) ya yb
  let k ← ksLinkProgB 12
  pure (o,k)

def spongeGood (q : Stack) : Prop :=
  let c := logicalStack q
  Lvm.KG.OutRel 13 25 c (yOfB c) ∧ LinkRelB c

variable {β : Type} [Finite β] {C : List Ev → Set β}

open Classical in
noncomputable def callerSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (rd : Rider β) (ar : E2 → AccRider β) (phi : List E2 → E2) (SA SB : β → E2)
    (hlam : ∀ l, (ar l).lam = l) (hphi : ∀ l, (ar l).phi = phi)
    (hstart : ∀ l q, (ar l).P q [] [] = SA q + l * SB q)
    (stk : β → Stack) (ya yb : E2) :
    Spec (caller phi ya yb)
      (Doomed C (fun q ↦ Lvm.KG.OutRel 13 25 (logicalStack (stk q)) (yOfB (logicalStack (stk q))) ∧
        ZeroOnF (rd.δ q) [] 21 ∧ ya = SA q ∧ yb = SB q ∧ R q))
      (fun o hist ↦ CoreShape o ∧ Doomed C (fun q ↦ o.1.CycleHolds true 0 (logicalStack (stk q)) ∧
        Six.riderClaims rd ar q o.2.1 o.2.2 ∧ R q) hist) εS 0 0 := by
  let side := fun q ↦ ZeroOnF (rd.δ q) [] 21 ∧ ya = SA q ∧ yb = SB q ∧ R q
  unfold caller
  refine (starterSpec hst hcard side stk).bind' fun s ↦ ?_
  by_cases hs : s.Shape
  · exact (layersSpec hst hcard R rd ar phi SA SB hlam hphi hstart s hs stk ya yb).mono
      (fun _ h ↦ h.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  · exact Spec.dead.mono (fun _ h ↦ hs h.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

open Classical in
/-- The link claim is on the restored logical stack. The accumulator leaf
and the wire endpoint refer to the committed instance of the typed rider. -/
noncomputable def spongeSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
    (Ti : TInst6) (rd : Rider β) (stk : β → Stack) (ya yb : E2) :
    Spec (sponge Ti ya yb)
      (Doomed C (fun q ↦ spongeGood (stk q) ∧ ZeroOnF (rd.δ q) [] 21 ∧
        ya = Six.accValue Ti 0 (stk q) ∧ yb = Six.accValue Ti 1 (stk q) ∧ R q))
      (fun o hist ↦ CoreShape o.1 ∧ o.2.length = 18 ∧ Doomed C (fun q ↦
        o.1.1.CycleHolds true 0 (logicalStack (stk q)) ∧ (cLinkB o.2).Holds 22 (logicalStack (stk q)) ∧
        (leafClaimB o.1.2.2).Holds 22 (stk q) ∧ o.1.2.1.wfin = rd.W q o.1.2.1.γ o.1.2.1.xpt o.1.2.1.ry ∧ R q) hist)
      εS 0 0 := by
  let st := fun q ↦ logicalStack (stk q)
  let pts := fun q ↦ (accPtOf 0 (stk q),accPtOf 1 (stk q))
  let ar := accRiderB Ti pts
  unfold sponge
  refine ((callerSpec hst hcard (fun q ↦ LinkRelB (st q) ∧ R q) rd ar (phiAcc Ti)
    (fun q ↦ Six.accValue Ti 0 (stk q)) (fun q ↦ Six.accValue Ti 1 (stk q))
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun l q ↦ accRiderB_start Ti pts l q (accPtOf_length ..) (accPtOf_length ..))
    stk ya yb).mono (fun _ hd ↦ Doomed.mono hd fun _ ⟨ho,hz,ha,hb,hl,hr⟩ ↦ ⟨⟨ho,hl⟩,hz,ha,hb,hr⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun o ↦ ?_
  by_cases hs : CoreShape o
  swap
  · exact Spec.dead.mono (fun _ h ↦ hs h.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  let side := fun q ↦ o.1.CycleHolds true 0 (st q) ∧ Six.riderClaims rd ar q o.2.1 o.2.2 ∧ R q
  refine (((ksLinkSpecB hst hcard 12 10 (by decide) contRowsB contRowsB_bounds st
    (fun q x l ↦ yOfB (st q) l x) (fun q ↦ mOfB (st q)) (fun q ↦ xOfB (st q)) side).some).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun _ ⟨hl,he,ht,hr⟩ ↦ ⟨he,ht,hl,hr⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun k ↦ ?_
  refine (Spec.ret _).mono (fun _ hd ↦ ⟨hs,hd.1,Doomed.mono hd.2 fun q ⟨he,hl,ha,hw,hr⟩ ↦
    ⟨linkSum_of_holds (by simp [hd.1]) hl,he,⟨hw,?_⟩,hr⟩⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  rw [Tree.mle_seven _ hs.2.2.2.2.2.1]
  exact (leafClaimB_holds Ti stk o.2.2 q).mpr ha

end Lvm6.KBB.Four
