import EVSample
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 400000

namespace Lvm6.Node2.EV.Row
open Lvm6.Node.Dep Lvm6.QC Lvm6.QC.PQ2 Lvm6.QC.L1PQ2
open Lvm6.Whir.PQ.TermP1
open Lvm6.Whir.PQ.BLD (bFmt)
open LeanVM.Parameters LeanVM.Protocol.Compile
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK

variable {c : Ctx} {M : Mem}

def decodeRound (M : Mem) (x : RndC) : Whir.Rnd E2 :=
  ⟨ev2 M x.u₀, ev2 M x.w, ev2 M x.c₀, ev2 M x.c₁, ev2 M x.α, ev2 M x.β⟩

theorem decodeRounds (M : Mem) (rc : List RndC) : RndsRep M rc (rc.map (decodeRound M)) := by
  induction rc with
  | nil => exact .nil
  | cons x xs ih => exact .cons ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ ih

/-- Establish the shared weight cells at the actual memory, and the values for
    every represented list of rounds. This is stronger than selecting one execution. -/
theorem valsForL1 (rc : List RndC) (hi : List C2) (ps : List Cell)
    (rows : List (List (Option ℕ))) (gate : Cell) (hg : gate.val M = 1) :
    HsA c M (valsGenW false 18 4 13 rc hi ps rows gate) fun o =>
      WsRep M ps o.2 14 ∧ ∀ rs, RndsRep M rc rs → ∀ p : Fin 46 → Fin (2 ^ 18),
        QC.posOf M ps = List.ofFn (fun k ↦ (p k : ℕ)) →
        o.1.map (ev2 M) = List.ofFn (mid1PQ_17.vals rs (hi.map (ev2 M)) p (rowsOf M rows)) := by
  intro ptr holds asserts
  constructor
  · exact (valsGenW_ok false 18 4 13 (by decide) 46 c M rc _ (decodeRounds M rc)
      hi ps rows gate hg ptr holds asserts).2
  · intro rs hr
    exact (valsGenW_ok false 18 4 13 (by decide) 46 c M rc rs hr hi ps rows gate hg ptr holds asserts).1

def l1Layout (a : ℕ) : List OEv :=
  layRounds 9 4 a ++ layTailPQ2Smp 4 80 6 46 (P17.lvl 1) 32 17 32 1 1 16 (a + 27 * 4)

noncomputable def l1Program :=
  Whir.roundsP Whir.chalE2 mid1PQ_17.g 4 >>= fun rs =>
    Whir.PQ.tailPQ mid1PQ_17.L Whir.chalE2 159 (V2 bFmt).N.na mid1PQ_17.ht mid1PQ_17.wd
      mid1PQ_17.i mid1PQ_17.gs mid1PQ_17.gQ (V2 bFmt).N.smpOK (mid1PQ_17.vals rs) >>= fun t =>
    pure (rs,t)

def level1Rep (M : Mem) (a : ℕ) (o : List RndC × PQ2TailOutC × List (List C2)) : Prop :=
  WsRep M o.2.1.ps o.2.2 14 ∧
  RunsO M (l1Layout a) l1Program
    (fun res => RndsRep M o.1 res.1 ∧ PQ2TailRep M 80 (by decide) o.2.1 res.2)

theorem reduceRoundBind {α β : Type} (a : α) (f : α → BM β) : ((pure a : BM α) >>= f) = f a := by
  funext p
  simp only [bind_apply, pure_apply, Ptr.adv_nil, List.nil_append]

theorem oneGenerator (B a : ℕ) (gate : Cell) :
    levCall1PQ2 B a gate =
      level1PQ2SmpGen 4 4 80 46 (posGen (bOf B 1) 18 7 6 46)
      (valsGenW false 18 4 13 (roundsCells 4 a)) 9 (P17.lvl 1) 32 1 a gate := by
  unfold levCall1PQ2 level1PQ2SmpGen
  simp only [roundsGen_eq,reduceRoundBind]

theorem posOne (B : ℕ) : PosOK mid1PQ_17.L.pos (posGen (bOf B 1) 18 7 6 46) :=
    posE2Har (bOf B 1) 18 7 6 46 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem callOne (B a : ℕ) (gate : Cell) (hg : gate.val M = 1) (hs : sampleOKAt M a) :
    HsA c M (levCall1PQ2 B a gate) (level1Rep M a) := by
  rw [oneGenerator]
  exact level1PQ2SmpHar (c := c) mid1PQ_17.L 4 80 14 (by decide) smpOKD
    mid1PQ_17.vals _ (valsGenW false 18 4 13) (posOne B) (valsForL1 (c := c) (M := M))
    (gF := 9) (ht := 17) (wd := 32) (i := 1) (gSmp := 1) (gQ := 16)
    (by decide) (by decide) (by decide) (P17.lvl 1) 32 1 a gate hg hs

theorem withCCSample (I : Inp) (vT vS : C2) (B : ℕ) (gate : Cell) (hg : gate.val M = 1)
    {Q : Unit → Prop}
    (h : sampleOKAt M (I.aL 1) → HsA c M (ccGIEV I vT vS B gate) Q) :
    HsA c M (ccGIEV I vT vS B gate) Q :=
  fun ptr hl ha => h (ccSampleOK I vT vS B gate hg ptr hl ha) ptr hl ha

/-- The original level-1 run follows from the entire deployed generator's assertion.
    The level-1 premise is obtained from the same execution of level 2. -/
theorem ccLevel1 (I : Inp) (vT vS : C2) (B : ℕ) (gate : Cell) (hg : gate.val M = 1) :
    HsA c M (ccGIEV I vT vS B gate) fun _ =>
      ∃ o, level1Rep M (I.aL 1) o := by
  refine withCCSample I vT vS B gate hg fun h => ?_
  unfold ccGIEV
  refine nextStep fun _ => nextStep fun _ => ?_
  refine hsA_bind (callOne B (I.aL 1) gate hg h) fun o ho => ?_
  exact fun _ _ _ => ⟨o,ho⟩

theorem goLevel1 (r : Lvm6.QR.EV.RideOutEV) (lay : Lvm.Typed.Lay)
    (B : ℕ) (gate : Cell) (hg : gate.val M = 1) :
    HsA c M (ccGo r lay B gate) fun _ => ∃ o, level1Rep M (inpD.aL 1) o := by
  unfold ccGo
  exact nextStep fun pr => ccLevel1 (inpReal (outOfRideEV r) lay pr.1 pr.2.1 pr.2.2)
    r.vT (r.d.enS.getD 64 pr.1) B gate hg
end Lvm6.Node2.EV.Row
