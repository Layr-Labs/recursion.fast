import EVStage
set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 150000
namespace Lvm6.Node2.EV.Row
open Lvm6.Node.Split Lvm6.PQ2Params17 Lvm6.K.RideP.EV Lvm6.Node.Dep
open Multiproof.SmallCaps2 (vS2)
open Lvm6.Whir.PQ.TermP1 (whirPPQ2)
open RecursionFast Lvm Lvm.Replay Lvm6.Q Lvm6.QK Lvm6.Node
open Lvm.QLink (lw laneK slenS)
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK.W Lvm.QSig LeanVM.Parameters
open Multiproof.SmallCaps
set_option hygiene false in
local notation "τW" => decode6 P6 ws
set_option hygiene false in
local notation "πW" => reassemble6 P6 (decode6 P6 ws)
open Lvm6.Node2.EV.OpenSlots
open Lvm6.QC.PQ2 Lvm6.QC.L1PQ2

variable {c : Ctx} {M : Mem}

abbrev C0 := List QC.RndC × QC.TailOutC × List (List C2)
abbrev C1 := List QC.RndC × PQ2TailOutC × List (List C2)
def repZero (M : Mem) (l : C0) (u : U0) : Prop :=
  QC.LevelRep M (l.1, l.2.1) u ∧ QC.WsRep M l.2.1.ps l.2.2 18
def repOne (M : Mem) (l : C1) (v : U1) : Prop :=
  QC.RndsRep M l.1 v.1 ∧ PQ2TailRep M 80 (by decide) l.2.1 v.2
def zeroOK (M : Mem) (l : C0) : Prop :=
  QC.RunsO M (mid0EV.lay a0EV) progZero (repZero M l)

theorem layEq (a : ℕ) :
    QC.layRounds (P17.lvl 0).gFold 5 a ++ QC.layTail 5 16 12 75 (P17.lvl 0) (QC.wdOf 0) Whir.mid0.ht
      Whir.mid0.wd (P17.lvl 1).lv Whir.mid0.gO Whir.mid0.gQ (a + 27 * 5) =
      mid0EV.lay a := by
  unfold MidP.lay
  exact congrArg₂ (· ++ ·) (congrArg (fun i => QC.layRounds i 5 a)
    (show (P17.lvl 0).gFold = mid0EV.g from rfl)) (by
      rw [show Whir.mid0.ht = 18 from rfl, show Whir.mid0.wd = 32 from rfl,
        show (P17.lvl 1).lv = 3 from rfl, show Whir.mid0.gO = 16 from rfl, show Whir.mid0.gQ = 17 from rfl]
      rfl)

theorem retarget {α : Type} {q : BM α} {p r : α → Prop}
    (e : p = r) (hp : HsA c M q p) : HsA c M q r := e ▸ hp

theorem zeroCall (I : Inp) (B : ℕ) (gate : Cell) (hg : gate.val M = 1)
    (h : I.aL 0 = a0EV) :
    HsA c M (levCall I B 0 gate) (zeroOK M) :=
  retarget (congrArg (fun u l => QC.RunsO M u progZero (repZero M l))
    ((layEq (I.aL 0)).trans (congrArg mid0EV.lay h))) (lev0_hsA I B gate hg)

theorem oneCall (I : Inp) (B : ℕ) (gate : Cell) (hg : gate.val M = 1)
    (h : I.aL 1 = a1EV) (hs : sampleOKAt M (I.aL 1)) :
    HsA c M (levCall1PQ2 B (I.aL 1) gate) (level1Rep M a1EV) := by
  rw [h] at hs ⊢
  exact callOne B a1EV gate hg hs

def lastOK (M : Mem) (l : C0) (k : C1) (cl : (List E2 → E2) × E2) : Prop :=
  ∀ u v, repZero M l u → repOne M k v → QC.WsRep M k.2.1.ps k.2.2 14 →
    QC.RunsO M (lay2EV a2EV) (lastProgram cl u v) (fun y => y = true)

theorem openingFromLast (cl : (List E2 → E2) × E2) (l : C0) (k : C1)
    (h0 : zeroOK M l) (h1 : level1Rep M a1EV k) (hf : lastOK M l k cl) :
    QC.RunsO M layOEV (whirPPQ2 cl) (fun y => y = true) := by
  rw [openingDecomp]
  refine QC.runsO_bind (l₁ := mid0EV.lay a0EV) (l₂ := lay1EV a1EV ++ lay2EV a2EV)
    (p := progZero) (P := repZero M l) h0 fun u hu => ?_
  exact QC.runsO_bind (l₁ := l1Layout a1EV) (l₂ := lay2EV a2EV) (P := repOne M k)
    (p := l1Program) h1.2 fun v hv => hf u v hu hv h1.1

theorem firstTwo (I : Inp) (vT vS : C2) (B : ℕ) (gate : Cell) (hg : gate.val M = 1)
    (hp : I.aL 0 = a0EV) (hq : I.aL 1 = a1EV) :
    HsA c M (ccGIEV I vT vS B gate) fun _ =>
      ∃ l k, zeroOK M l ∧ level1Rep M a1EV k := by
  refine withCCSample I vT vS B gate hg fun hs => ?_
  unfold ccGIEV
  refine nextStep fun _ => ?_
  refine hsA_bind (zeroCall I B gate hg hp) fun l hl => ?_
  refine hsA_bind (oneCall I B gate hg hq hs) fun k hk => ?_
  exact fun _ _ _ => ⟨l,k,hl,hk⟩

theorem goTwo (r : Lvm6.QR.EV.RideOutEV) (lay : Lvm.Typed.Lay)
    (B : ℕ) (gate : Cell) (hg : gate.val M = 1) :
    HsA c M (ccGo r lay B gate) fun _ => ∃ l k, zeroOK M l ∧ level1Rep M a1EV k := by
  unfold ccGo
  exact nextStep fun pr => firstTwo (inpReal (outOfRideEV r) lay pr.1 pr.2.1 pr.2.2)
    r.vT (r.d.enS.getD 64 pr.1) B gate hg inputStarts.1 inputStarts.2.1
end Lvm6.Node2.EV.Row
