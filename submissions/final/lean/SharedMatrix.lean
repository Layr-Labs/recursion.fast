import SharedGate
import UnifiedGridSpec
import PackedBundle0335
import BitLabels
import SharedCore
section
namespace Packed674.Shared
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (States inState)
open Lvm.E2V Lvm6.KPack Lvm6.KBB Lvm.ASM Lvm.E2T Lvm6.K Lvm6.Ty Lvm.Typed Lvm.Loop
open Lvm (FE2 FK)
open scoped ENNReal
open Packed674.Compact.Matrix Lvm6.PhB
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000
noncomputable section
structure MatrixOut where
  layer : KClaim E2
  ry : List E2
  full : E2
def matrixStage (cols : Columns) (Q : Program) (ly : Lay) (t : GateOut) (g : E2) : VerifierProgram MatrixOut :=
  let c := t.layer
  let s := wireScale c.point
  block c.point 2 2 3 6 (c.value + iotaSB 12 2 c) (s * wBatchE g t.abc) >>= fun b =>
  VerifierProgram.require (s ≠ 0 ∧ b.1 ≠ 0) >>= fun _ =>
  e2Read >>= fun full =>
  let ry := b.2.1 ++ b.2.2.1
  let p := changePoint c.point ry
  VerifierProgram.require (p.1 ≠ 0) >>= fun _ =>
  let rem := b.2.2.2 + b.1 * (p.1 * wireMES (substitute cols (entsE Q ly)) xVars g t.rx p.2 * full)
  sumcheckE2 gC3 rem 4 (List.replicate 3 none) >>= fun v =>
  let zy := b.2.2.1 ++ v.1
  layerTailBW (fun i => Wt9F c.weights i zy) b.2.1 (zy,v.2) >>= fun out =>
  pure ⟨out,ry,full⟩
variable {β : Type} [Finite β] {C : List Ev → Set β}
variable (cols : Columns) (Q : Program) (ly : Lay) (bound : ∀ i < 2^yVars, ∀ j ∈ cols i, j < 2^yVars) (z : β → ℕ → LeanVM.Parameters.K) (hly : ly.Ok Q)
variable (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
include hst hcard hly bound
open Classical in
def matrixStageSpec (T : β → States) (t : GateOut) (g : E2)
    (hs : ClaimShapeB 12 t.layer) (hr : t.rx.length = xVars) :
    Spec (matrixStage cols Q ly t g)
      (Doomed C fun q => ClaimTrueB (afterRoundB (T q) 2) 12 t.layer ∧
        wBatchE g t.abc = wBatchE g (vals3 Q ly (Packed674.Compact.Matrix.restore cols (z q)) t.rx) ∧ R q)
      (fun p h => ClaimShapeB 12 p.layer ∧ p.ry.length = yVars ∧
        Doomed C (fun q => ClaimTrueB (T q) 12 p.layer ∧
          p.full = mleYE p.ry (embed (z q)) ∧ R q) h) εS 0 0 := by
  let c := t.layer
  let s := wireScale c.point
  let init := c.value + iotaSB 12 2 c
  have hc : c.point.length = 15 := hs.1
  unfold matrixStage
  dsimp only
  by_cases hn : s ≠ 0
  · refine ((midSpec c.point (keepStable hst R) (keepBound hcard R) (substitute cols (entsE Q ly)) z
      T c.weights hc g t.rx init (s * wBatchE g t.abc)).mono
      ?_ (fun _ _ hp => hp) le_rfl le_rfl le_rfl).bind' fun b => ?_
    · intro _ hd q hq h
      refine hd q hq.1 ⟨claimTrueB_of_iota (T q) 2 12 (by decide) c hc h.1,?_,hq.2⟩
      have e := h.2
      rw [wire_start g t.rx c.point cols bound Q ly hly hr] at e
      exact mul_left_cancel₀ hn e
    · by_cases hx : b.2.1.length = 15
      · by_cases hu : b.2.2.1.length = 6
        · let x := b.2.1
          let u := b.2.2.1
          let ry := x++u
          let p := changePoint c.point ry
          let A := fun q => b.2.2.2 = FXB9 (T q) 12 c.weights x 1 u +
            b.1 * tCubeSumF 6 (fun y => wireTerm (substitute cols (entsE Q ly)) g t.rx c.point (z q) (x++y)) u
          refine (Spec.require (Post := fun _ h => Doomed (keep C R) A h)
            (fun _ hp _ => hp.2.2)).bind' fun _ => ?_
          refine (e2ReadSpec (T := 0) (keepStable hst R) A zero_le).bind' fun full => ?_
          let B := fun q => full = mleYE ry (embed (z q)) ∧ R q
          let rem := b.2.2.2 + b.1 * (p.1 * wireMES (substitute cols (entsE Q ly)) xVars g t.rx p.2 * full)
          refine (Spec.require (Post := fun _ h =>
            Doomed C (fun q => rem = FXB9 (T q) 12 c.weights x 1 u ∧ B q) h)
            ?_).bind' fun _ => ?_
          · intro _ hp nz q hq good
            apply hp q ⟨hq,good.2.2⟩
            unfold A
            rw [wire_finish c.point (substitute cols (entsE Q ly)) (fun e he => (substitute_fit cols bound Q ly hly e he).2.1) z g t.rx hr q x u hu nz,← good.2.1]
            exact cancelTail _ _ _ good.1
          · refine (sumcheckGSpec (T := 0) hst hcard B
              (FXB9_plainFamily 12 c.weights T x 1) (count := 4) (by decide)
              (by decide) (g := gC3) (by decide) errG_c3 3 u rem (by rw [hu])).bind' fun v => ?_
            by_cases hv : v.1.length = 3
            · have hz : (u++v.1).length = 9 := by rw [List.length_append,hu,hv]
              refine ((tailSpecMultiW (T := 0) hst hcard B T 12
                (fun i => Wt9F c.weights i (u++v.1)) x hx (u++v.1,v.2) hz errG_c4B).mono ?_
                (fun _ _ hh => hh) le_rfl le_rfl le_rfl).bind' fun out => ?_
              · intro _ hp
                exact Doomed.mono hp.2 fun q h => ⟨by
                  rw [FXB9_full _ _ _ _ _ _ hz,one_mul,phiB9]; exact h.1,h.2⟩
              · refine (Spec.ret _).mono ?_ (fun _ _ hh => hh) le_rfl le_rfl le_rfl
                intro _ hp
                exact ⟨hp.1,by change (x++u).length = _; rw [List.length_append,hx,hu],hp.2⟩
            · exact Spec.dead.mono (fun _ hp => hv hp.1) (fun _ _ hh => hh) le_rfl le_rfl le_rfl
        · exact Spec.dead.mono (fun _ hp => hu hp.2.1) (fun _ _ hh => hh) le_rfl le_rfl le_rfl
      · exact Spec.dead.mono (fun _ hp => hx (hp.1.trans hc)) (fun _ _ hh => hh) le_rfl le_rfl le_rfl
  · refine ((midSpec c.point (keepStable hst (fun _ => False))
      (keepBound hcard (fun _ => False)) (substitute cols (entsE Q ly)) z T c.weights hc g t.rx init (s * wBatchE g t.abc)).mono
      (fun _ _ _ hq => hq.2.elim) (fun _ _ hp => hp) le_rfl le_rfl le_rfl).bind' fun b => ?_
    refine (Spec.require (Post := fun _ _ => False) (fun _ _ h => hn h.1)).bind' fun _ => Spec.dead
end
end Packed674.Shared
end
section
namespace Packed674.Shared
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (States inState)
open Lvm.E2V Lvm6.KPack Lvm6.KBB Lvm.ASM Lvm.E2T Lvm6.K Lvm6.Ty Lvm.Typed Lvm.Loop
open Lvm (FE2 FK)
open scoped ENNReal
open Packed674.Compact.Matrix Lvm6.PhB
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000
noncomputable section
structure EndOut where
  sp : SpOutB
  ry : List E2
  bits : E2
  full : E2
def joined (cols : Columns) (Q : Program) (ly : Lay) : VerifierProgram EndOut :=
  gPoint 6 26 >>= fun r =>
  e2Samples 1 5 >>= fun tau =>
  gateStage (r.take 15) tau ((r.drop 15).take 9) (r.drop 24) >>= fun t =>
  e2Sample 2 >>= fun g =>
  matrixStage cols Q ly t g >>= fun m =>
  layer6Multi 12 3 m.layer >>= fun bot =>
  e2Read >>= fun bits =>
  pure ⟨(bot,t.endpoint),m.ry,bits,m.full⟩
variable {β : Type} [Finite β] {C : List Ev → Set β}
variable (cols : Columns) (Q : Program) (ly : Lay) (bound : ∀ i < 2^yVars, ∀ j ∈ cols i, j < 2^yVars) (z : β → ℕ → LeanVM.Parameters.K) (hly : ly.Ok Q)
variable (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
include hst hcard hly bound
open Classical in
def joinedSpec (col : β → ℕ → K) (Y : β → ℕ → ℕ → K) :
    Spec (joined cols Q ly)
      (Doomed C fun q => RegionValidB 12 (col q) ∧ OutRel29 12 25 (col q) (Y q) ∧
        WiringRelE Q ly (Packed674.Compact.Matrix.restore cols (z q)) ∧ R q)
      (fun p h => SpongeShapeB 12 p.sp ∧ p.ry.length = yVars ∧
        Doomed C (fun q => SpongeClaimsB 12 25 (col q) (Y q) p.sp ∧
          p.full = mleYE p.ry (embed (z q)) ∧ R q) h) εS 0 0 := by
  let D := fun q => mitmDeltaB 12 (col q) (Y q)
  let G := fun q => deltaZE Q ly (Packed674.Compact.Matrix.restore cols (z q))
  let I := fun q => inState 12 (col q)
  let S := fun q => topStateOf 12 (col q) (Y q)
  unfold joined
  refine ((startSpec D G R hst hcard).mono ?_
    (fun _ _ hp => hp) le_rfl le_rfl le_rfl).bind' fun r => ?_
  · intro _ hd q hq h
    obtain ⟨v,m⟩ := valid_of_mitmDeltaB_zero 12 25 (col q) (Y q) (by decide) (by decide) h.1.2.1
    exact hd q hq ⟨v,m,wiringRelE_of_zeroOn Q ly hly _ h.2.2.1,h.1.2.2⟩
  by_cases hr : r.length = 27
  case neg => exact Spec.dead.mono (fun _ hp => hr hp.1) (fun _ _ hh => hh) le_rfl le_rfl le_rfl
  refine ((fiveSpec D G R hst hcard r).mono (fun _ hp => hp.2)
    (fun _ _ hp => hp) le_rfl le_rfl le_rfl).bind' fun tau => ?_
  by_cases ht : tau.length = 5
  case neg => exact Spec.dead.mono (fun _ hp => ht hp.1) (fun _ _ hh => hh) le_rfl le_rfl le_rfl
  have ha : (r.take 15).length = 15 := by simp [hr]
  have hy : ((r.drop 15).take 9).length = 9 := by simp [hr]
  have hτ : (r.take 15 ++ tau).length = xVars := by rw [List.length_append,ha,ht]
  refine ((gateStageSpec Q ly (fun q => Packed674.Compact.Matrix.restore cols (z q)) hst hcard R (fun q => statesOfB (I q) 2) S
    (r.take 15) tau ((r.drop 15).take 9) (r.drop 24) ha ht hy).mono ?_
    (fun _ _ hp => hp) le_rfl le_rfl le_rfl).bind' fun t => ?_
  · intro _ hp q hq h
    refine hp.2 q hq ⟨hτ.le,?_,hr.le,mitmDeltaB_zeroOn 12 (by decide) (col q) (Y q) hr h.1,h.2.2⟩
    intro i hi
    rw [hτ, Nat.sub_self, pow_zero, Nat.lt_one_iff] at hi
    rw [hi]
    unfold G
    rw [← zeroGE_cube Q ly (Packed674.Compact.Matrix.restore cols (z q)) hτ]
    exact h.2.1.symm
  by_cases hs : ClaimShapeB 12 t.layer
  case neg => exact Spec.dead.mono (fun _ hp => hs hp.1) (fun _ _ hh => hh) le_rfl le_rfl le_rfl
  by_cases he : ClaimShapeB 12 t.endpoint
  case neg => exact Spec.dead.mono (fun _ hp => he hp.2.1) (fun _ _ hh => hh) le_rfl le_rfl le_rfl
  by_cases hx : t.rx.length = xVars
  case neg => exact Spec.dead.mono (fun _ hp => hx hp.2.2.1) (fun _ _ hh => hh) le_rfl le_rfl le_rfl
  by_cases hv : t.abc.length = 3
  case neg => exact Spec.dead.mono (fun _ hp => hv hp.2.2.2.1) (fun _ _ hh => hh) le_rfl le_rfl le_rfl
  let B := fun q => ClaimTrueB (S q) 12 t.endpoint ∧ R q
  let A := fun q => ClaimTrueB (statesOfB (I q) 2) 12 t.layer ∧ B q
  refine ((gammaSpec (keepStable hst A) (keepBound hcard A) t.abc
    (fun q => vals3 Q ly (Packed674.Compact.Matrix.restore cols (z q)) t.rx) hv (fun q => by simp [vals3])).mono
    (fun _ hp q hq h => hp.2.2.2.2 q hq.1 ⟨hq.2.1,hq.2.2.1,h,hq.2.2.2⟩)
    (fun _ _ hp => hp) le_rfl le_rfl le_rfl).bind' fun g => ?_
  refine ((matrixStageSpec cols Q ly bound z hly hst hcard B
    (fun q => statesOfB (I q) 3) t g hs hx).mono
    (fun _ hp q hq h => hp q ⟨hq,(claimTrueB_round (I q) (d := 2) (by decide) 12 t.layer).2 h.1,
      h.2.2⟩ h.2.1)
    (fun _ _ hp => hp) le_rfl le_rfl le_rfl).bind' fun m => ?_
  by_cases hm : ClaimShapeB 12 m.layer
  case neg => exact Spec.dead.mono (fun _ hp => hm hp.1) (fun _ _ hh => hh) le_rfl le_rfl le_rfl
  by_cases hry : m.ry.length = yVars
  case neg => exact Spec.dead.mono (fun _ hp => hry hp.2.1) (fun _ _ hh => hh) le_rfl le_rfl le_rfl
  let U := fun q => m.full = mleYE m.ry (embed (z q)) ∧ B q
  refine ((layerSpecMulti (T := 0) hst hcard U (fun q => statesOfB (I q) 4)
      3 12 (by decide) m.layer hm errG_c4B).mono
    (fun _ hp => Doomed.mono hp.2.2 fun q h =>
      ⟨(claimTrueB_round (I q) (d := 3) (by decide) 12 m.layer).2 h.1,h.2⟩)
    (fun _ _ hp => hp) le_rfl le_rfl le_rfl).bind' fun bot => ?_
  by_cases hb : ClaimShapeB 12 bot
  case neg => exact Spec.dead.mono (fun _ hp => hb hp.1) (fun _ _ hh => hh) le_rfl le_rfl le_rfl
  refine ((e2ReadSpec (T := 0) hst
    (fun q => ClaimTrueB (statesOfB (I q) 4) 12 bot ∧ U q) zero_le).mono
    (fun _ hp => hp.2) (fun _ _ hp => hp) le_rfl le_rfl le_rfl).bind' fun bits => ?_
  refine (Spec.ret _).mono ?_ (fun _ _ hh => hh) le_rfl le_rfl le_rfl
  intro _ hd
  exact ⟨⟨hb,he⟩,hry,Doomed.mono hd fun q h => ⟨h.1.1,h.2.1,h.1.2,h.2.2⟩⟩
end
end Packed674.Shared
end
section
namespace Packed674.Shared
open Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm.Typed
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open Packed674.Unified.Terminal
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
def EndOut.wire (p : EndOut) : Wire.Result := ⟨⟨p.ry,p.bits⟩,1,p.full⟩
open Packed674.Compact.Matrix
variable (cols : Columns)
def gridFront (ly : Lay) (x : Hdr) : VerifierProgram StackClaim6 :=
  joined cols program ly >>= fun p =>
  PhB.accProgBoth (iBdep x).Ti0.Q (iBdep x).Ti0.lay (iBdep x).Ti1.Q (iBdep x).Ti1.lay x.accIn >>= fun _ =>
  Grid.Compact.finish p.sp p.wire x
variable (bound : ∀ i < 2^yVars, ∀ j ∈ cols i, j < 2^yVars)
variable (x : Hdr) (s : Stack) (low : ∀ i < 2^21, s i ∈ Lvm6.Subfield32.low)
include bound in
def gridStart (ly : Lay) (ok : ly.Ok program) :
    Spec (joined cols program ly)
      (fun _ => ¬ Grid.Compact.good cols ly x s)
      (fun p _ => KBB.SpongeShapeB 12 p.sp ∧
        ¬ (p.wire.valid (publicWords x) s ∧ Grid.claims s p.sp ∧ Grid.matrix x))
      Params17BS.εIB_enn 0 0 := by
  refine (joinedSpec cols program ly bound (fun _ => Placement.view s (publicWords x)) ok
    (C := fun _ => (Set.univ : Set Unit)) (fun _ _ _ => rfl) (fun _ => by simp)
    (fun _ => Grid.matrix x) (fun _ => Placement.column s) (fun _ => Placement.output s)).mono
    (fun _ hp _ _ h => hp ⟨h.2.2.2,⟨h.1,h.2.1⟩,h.2.2.1⟩) ?_
    Params17BS.eps25_le_εIB le_rfl le_rfl
  intro p h hp
  refine ⟨hp.1, fun t => hp.2.2 () (Set.mem_univ _) ⟨t.2.1,?_,t.2.2⟩⟩
  unfold Lvm6.Ty.mleYE
  rw [hp.2.1]
  change p.full = Placement.atPoint (2^21) p.ry (Placement.view s (publicWords x))
  simpa only [Wire.Result.valid,EndOut.wire,one_mul] using t.1
include bound low in
def gridSpec (ly : Lay) (ok : ly.Ok program) :
    Spec (gridFront cols ly x)
      (fun _ => ¬ Grid.Compact.good cols ly x s)
      (fun out _ => ¬ out.Holds 21 s) Params17BS.εIB_enn 0 0 :=
  (gridStart cols bound x s ly ok).bind' fun p =>
  if hs : KBB.SpongeShapeB 12 p.sp then
    ((Grid.accumulator x s p.sp p.wire).mono
      (fun _ hp => hp.2) (fun _ _ hp => hp) le_rfl le_rfl le_rfl).bind' fun _ =>
    Grid.Compact.finishSpec p.sp p.wire x s low hs
  else Spec.dead.mono (fun _ hp => hs hp.1) (fun _ _ h => h) le_rfl le_rfl le_rfl
end
end Packed674.Shared
end
section
namespace Packed674.Columns14.SharedLayout
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.V Lvm6.CompactB Lvm6.Balanced
open Machine RowFold LeanVM.Parameters
open Machine.Chain (Span initialSpans four bridge validSpan)
set_option maxRecDepth 20000
set_option autoImplicit false
def slots : List (Nat × Nat) :=
  [(0,11)] ++ List.replicate 6 (0,6) ++
  List.replicate 15 (3,7) ++ List.replicate 5 (4,8) ++ [(3,0)] ++
  List.replicate 4 (4,8) ++ [(9,8),(0,7),(0,6)] ++
  List.replicate 15 (2,7) ++ List.replicate 6 (3,7) ++ [(1,0)] ++
  List.replicate 3 (3,7) ++ [(4,8)] ++
  List.replicate 15 (2,7) ++ List.replicate 9 (3,7) ++
  [(4,8),(1,7)] ++ List.replicate 5 (1,7) ++ [(0,20)]
def widths := (slots.map Prod.snd).filter (· != 0)
def fields := (slots.map Prod.fst).sum
def dataEnd := 824 + 16 * fields
def packedSize := dataEnd + 8 * ((widths.sum - 48 + 63) / 64)
def logicalSize := 840 + 16 * fields + 8 * widths.length
def schedule : List Lvm6.V.Item :=
  [.G 6, .D 26] ++ V.rep 6 [.G 1] ++
  V.rep 15 (rnd 3 2) ++ V.rep 5 (rnd 4 3) ++ [.E 3] ++
  V.rep 4 (rnd 4 3) ++ [.E 9,.G 3,.G 2,.G 1] ++
  V.rep 15 (rnd 2 2) ++ V.rep 6 (rnd 3 2) ++ [.E 1] ++
  V.rep 3 (rnd 3 2) ++ [.E 4,.G 3] ++
  V.rep 15 (rnd 2 2) ++ V.rep 9 (rnd 3 2) ++
  [.E 4,.G 3,.E 1,.G 2] ++ V.rep 5 (rnd 1 1) ++ [.G 0]
def slotShape := slots.flatMap fun (n,w) =>
  (if n = 0 then [] else [n*16]) ++ (if w = 0 then [] else [8])
def queryShape := schedule.flatMap fun item => match item with
  | .E n => [n*16]
  | .G _ => [8]
  | .D _ => []
  | _ => [0]
theorem layout : fields = 222 ∧ widths.length = 91 ∧ widths.sum = 659 ∧
    packedSize = 4456 ∧ Front.packedSize - packedSize = 1344 ∧
    logicalSize = 5120 ∧ slotShape = queryShape ∧ 840 + queryShape.sum = logicalSize := by decide +kernel
theorem nonce_roundtrip (ns : List Nat) (n : Nat) :
    BitLabels.read widths n = some ns ↔ BitLabels.pack widths ns = some n :=
  ⟨BitLabels.pack_read,BitLabels.read_pack⟩
def frontSpans := msgsAux [] schedule 976 96
def replay : List Span :=
  let d := Front.logicalSize - logicalSize
  initialSpans ++ frontSpans ++ [(6984-d,56)] ++
    four (7040-d) ++ bridge (7856-d) 2 3840 ++ four (11912-d) ++
    bridge (12728-d) 2 3072 ++ four (16016-d)
theorem replay_layout : frontSpans.length = 117 ∧ replay.length = 271 ∧
    replay.all (fun m => decide (validSpan m)) = true := by decide +kernel
end Packed674.Columns14.SharedLayout
end
section
namespace Packed674.Columns14.SharedLayout
open RecursionFast Lvm Lvm.T Lvm.E2V Lvm6 Lvm6.V Lvm6.CompactB Lvm6.Tower32
open Packed674.Unified.Terminal Packed674.Unified.Terminal.Grid
open LeanVM.Parameters
set_option autoImplicit false
def capture (x : Hdr) : VF Packed674.Compact.Result :=
  VF.bind (VBMulti.Shared.verify Packed674.Compact.eval) fun r =>
  let o : Unified.Terminal.Wire.FastResult := ⟨r.ry,r.wEval,1,r.full⟩
  VF.bind (fAccProgBothPair TwinRuns.paired
    (x.accIn.1.map FE2.ofE2,FE2.ofE2 x.accIn.2)) fun _ =>
  VF.bind (fE2Sample 2) fun μ =>
  let c := adjustedOpt false r.sp.1 + μ * adjustedOpt true r.sp.2 + (μ*μ)*o.wEval
  VF.bind (Packed674.Compact.Batch.verify c) fun a =>
  VF.pure ⟨r.sp,o,μ,a⟩
def expand (pi : ByteArray) : Option ByteArray := do
  guard (pi.size ≥ packedSize)
  guard (pi[0]! == 0x53 && pi[7]! == 3)
  let stream := pi.extract 1 7 ++ pi.extract dataEnd packedSize
  guard (extractBitsU64 stream 659 29 == 0)
  let mut out := ByteArray.mk Cert.magicB.toArray
  out := pushU64LE (pushU64LE out 1) 131072
  out := out ++ pi.extract 8 824
  let mut off := 824
  let mut bit := 0
  for (n,w) in slots do
    if n != 0 then
      out := out ++ pi.extract off (off+16*n)
      off := off+16*n
    if w != 0 then
      out := pushU64LE out (extractBitsU64 stream bit w)
      bit := bit+w
  guard (off = dataEnd ∧ bit = widths.sum ∧ out.size = logicalSize)
  return out
end Packed674.Columns14.SharedLayout
end
section
namespace Packed674.Shared
open LeanVM.Parameters LeanVM.Protocol.Compile Lvm.E2V Lvm6.V
open Lvm Lvm6.VBMulti.Shared
set_option autoImplicit false
def decodeBlock (r : Lvm6.VBMulti.Shared.BlockOut) : Packed674.Shared.BlockOut :=
  (r.1.toE2, r.2.1.map FE2.toE2, r.2.2.1.map FE2.toE2, r.2.2.2.toE2)
theorem fastBlock_eq (r : List FE2) (d g e m : ℕ) (u v : FE2) :
    TwinF decodeBlock (block (r.map FE2.toE2) d g e m u.toE2 v.toE2)
      (fastBlock r d g e m u v) := by
  unfold fastBlock block
  simp only [fSumcheckB_eq]
  refine tw_bind (tw_e2Sample 1) fun b => ?_
  have h := tw_sumcheck 2 (d+1) (r.map some) (u+b*v)
  rw [toE2_add',toE2_mul',List.map_map,
    show Option.map FE2.toE2 ∘ some = some ∘ FE2.toE2 from rfl,← List.map_map] at h
  refine tw_bind h fun x => ?_
  exact tw_bind (tw_sumcheckPlain g (e+1) m x.2) fun t => tw_pure rfl
end Packed674.Shared
namespace Packed674.Shared
open LeanVM.Parameters Lvm.E2V Lvm6 Lvm6.V Lvm6.Ty Lvm6.VBMulti
open Packed674.Unified.Terminal Packed674.Unified.Terminal.Grid
open Lvm (FE2)
set_option autoImplicit false
set_option maxHeartbeats 650000
attribute [local irreducible] liveCache liveLay program liveOk
theorem scale_decode (a : List FE2) :
    (VBMulti.Shared.scale a).toE2 = wireScale (a.map FE2.toE2) := by
  have aux (l : List FE2) (c : FE2) :
      (l.foldl (fun u x => u*x*(1+x)) c).toE2 = c.toE2 * wireScale (l.map FE2.toE2) := by
    induction l generalizing c with
    | nil => simp [wireScale]
    | cons x l ih =>
      rw [List.foldl_cons,ih]
      simp only [wireScale,List.map_cons,List.prod_cons,toE2_mul',toE2_add',toE2_one']
      ring
  simpa only [VBMulti.Shared.scale,toE2_one',one_mul] using aux a 1
open Packed674.Compact
theorem matrix_decode (h : liveOk = true) (g : FE2) (rx y : List FE2) :
    (Packed674.Compact.eval g (rx++y)).toE2 =
      PhB.wireMES (Packed674.Compact.Matrix.substitute columns (entsE program liveLay))
        Lvm.Typed.xVars g.toE2 (rx.map FE2.toE2) (y.map FE2.toE2) :=
  eval_ok h g rx y
end Packed674.Shared
end
section
namespace Packed674.Shared
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6 Lvm6.V Lvm6.KBB Lvm6.VBMulti Lvm6.Tower32
open Packed674.Unified.Terminal Packed674.Unified.Terminal.Grid
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9000
attribute [local irreducible] liveCache liveLay program liveOk
theorem blockLengths (r : List FE2) (d g e m : ℕ) (u v : FE2) :
    TwinP (fun p => p.2.1.length = r.length ∧ p.2.2.1.length = m) decodeBlock
      (block (r.map FE2.toE2) d g e m u.toE2 v.toE2)
      (VBMulti.Shared.fastBlock r d g e m u v) := by
  unfold VBMulti.Shared.fastBlock block
  simp only [fSumcheckB_eq]
  refine tw_bindG (tw_e2Sample 1) fun b => ?_
  have h := tw_sumcheckL 2 (d+1) (r.map some) (u+b*v)
  rw [toE2_add',toE2_mul',List.map_map,
    show Option.map FE2.toE2 ∘ some = some ∘ FE2.toE2 from rfl,← List.map_map] at h
  refine twP_bind h fun x hx => twP_bind (tw_sumcheckPlainL g (e+1) m x.2) fun t ht => ?_
  exact twP_pure rfl ⟨by simpa using hx,ht⟩
def gateDecode (t : VBMulti.Shared.Top) : GateOut :=
  ⟨t.layer.dec,t.endpoint.dec,t.rx.map FE2.toE2,t.abc.map FE2.toE2⟩
theorem nzDecode (a : FE2) : a.toE2 ≠ 0 ↔ a ≠ 0 := by
  simp only [ne_eq,← toE2_zero',toE2_eq_iff,decide_eq_true_iff]
theorem gateRem (tau u abc : List FE2) (v b : FE2) :
    v.toE2 + b.toE2 * (eqPtPoly (tau.map FE2.toE2) (u.map FE2.toE2) *
      Lvm6.Ty.zfinE (abc.map FE2.toE2)) =
    (v + b * eqPtPoly tau u * (abc.getD 0 0 * abc.getD 1 0 + abc.getD 2 0)).toE2 := by
  simp only [Lvm6.Ty.zfinE, toE2_add',toE2_mul',toE2_getD,mul_assoc]
  rw [← coe_tE,map_eqPtPoly]
theorem gateTwin (r tau : List FE2) (hr : r.length = 27) :
    TwinP (fun t => t.rx.length = 20) gateDecode
      (gateStage ((r.take 15).map FE2.toE2) (tau.map FE2.toE2)
        (((r.drop 15).take 9).map FE2.toE2) ((r.drop 24).map FE2.toE2))
      (VBMulti.Shared.top r tau) := by
  simp only [gateStage,firstValue,firstWeight,VBMulti.Shared.top,eqKernelAFB_eq,laneWMitmB_eq,
    fSumcheckB_eq,WRep.dotB_eq,eqPtPolyB_eq,fMitmTailBB_eq,eqAtFB_eq]
  set rxm := r.take 15
  set rzy := (r.drop 15).take 9
  set rc := r.drop 24
  have hrxm : rxm.length = 15 := by simp [rxm,hr]
  have hrzy : rzy.length = 9 := by simp [rzy,hr]
  have hrc : rc.length = 3 := by simp [rc,hr]
  set wFwd : WRep := .tro (z6 rzy) (eqKernelAF (z6 rzy))
    (laneWMitm (eqKernelAF (rzy.drop 6)) (eqKernelAF rc)) (z6_length _) rfl
  have hwDec : wFwd.dec = linearTransposeF (mitmOutWt (rzy.map FE2.toE2) (rc.map FE2.toE2)) := by
    change linearTransposeF (outerUGF ((eqKernelAF (z6 rzy)).map FE2.toE2)
        ((laneWMitm (eqKernelAF (rzy.drop 6)) (eqKernelAF rc)).map FE2.toE2)) =
      linearTransposeF (mitmOutWt (rzy.map FE2.toE2) (rc.map FE2.toE2))
    refine congrArg linearTransposeF ?_
    rw [z6_eq (by omega), mitmOutWt_outer _ _ (by simp [hrzy]) (by simp [hrc]),
      ← coe_tE, map_laneWMitm, map_eqKernelAF, map_eqKernelAF, map_eqKernelAF,
      List.map_take, List.map_drop]
  have hinit : iotaSB 12 1 ⟨0, [], rxm.map FE2.toE2, linearTransposeF (mitmOutWt (rzy.map FE2.toE2) (rc.map FE2.toE2))⟩ =
      FE2.toE2 (iotaGB 12 1 rxm wFwd.rc) := by
    change iotaGB 12 1 (rxm.map tE) (rcRefF (linearTransposeF (mitmOutWt (rzy.map FE2.toE2) (rc.map FE2.toE2)))) =
      tE (iotaGB 12 1 rxm wFwd.rc)
    rw [VBMulti.map_iotaGB]
    refine congrArg (iotaGB 12 1 _) (funext fun rc_ => ?_)
    rw [← hwDec]
    exact (toE2_rc wFwd rc_).symm
  rw [hinit]
  refine twP_bind (blockLengths rxm 3 3 4 5 _ 0) fun b hb => ?_
  have hx : b.2.1.length = 15 := hb.1.trans hrxm
  have hu : b.2.2.1.length = 5 := hb.2
  refine tw_guardG _ _ ((nzDecode b.1).trans decide_eq_true_iff.symm) ?_
  refine tw_bindG (tw_e2Reads 3) fun abc => ?_
  dsimp only [decodeBlock]
  rw [gateRem]
  refine twP_bind (tw_sumcheckPlainL gC4B 5 4 _) fun v hv => ?_
  let y := b.2.2.1 ++ v.1
  have hy : y.length = 9 := by simp [y,hu,hv]
  dsimp only [scD]
  simp only [← List.map_append]
  refine tw_bindG (tw_mitmTailB 12 _ _ _ _ (fun x hx => ?_) (fun x _ => ?_)
    b.2.1 (y,v.2) hy) fun p => twP_pure (by simp [gateDecode]) (by simp [hx,hu])
  · have hl : (y.map FE2.toE2).length = 9 := by simp [hy]
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range, hx, ite_true,
      Option.map_some, Option.getD_some]
    rw [toE2_dot _ _ (z6_length _), z6_eq (by change 6 ≤ y.length; omega),
      wt9_weightedRef _ _ hl hx, hwDec]
    simp only [← coe_tE, map_eqLx9, map_eqKernelAF, y, rzy, List.map_take, List.map_drop]
  · rw [toE2_mul', ← coe_tE, map_eqPtPoly, map_eqAtF]
end Packed674.Shared
end
