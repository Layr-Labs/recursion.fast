import SixCheckpointChain
import Lvm6XBFront
import Subfield32TwinVTwBW
import Lvm6LenRun
import Lvm6LenP18

set_option autoImplicit false

namespace Lvm6.KBB.Four
open RecursionFast LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile Lvm.E2V
open LeanVM.Protocol.Whir.Sound
open Lvm6.XB (tPB)
open Lvm6.Subfield32.Deployed

theorem scheduleParts : opsOf (levsB P17B) (sched6B P17B) =
    [.rd] ++ (opsOf (levsB P17B) (commitPartB P17B) ++ (opsOf (levsB P17B) phaseItems ++
      (opsOf (levsB P17B) (ringPartB P17B) ++ opsOf (levsB P17B) (openPartB P17B)))) := by decide +kernel

theorem phaseNoOpen : noOpnB (opsOf (levsB P17B) phaseItems) = true := by decide +kernel
theorem commitNoOpen : noOpnB (opsOf (levsB P17B) (commitPartB P17B)) = true := by decide +kernel
theorem ringNoOpen : noOpnB (opsOf (levsB P17B) (ringPartB P17B)) = true := by decide +kernel

theorem commitB_ops : opsOf (levsB P17B) (commitPartB P17B) =
    [.cap 23 64] ++ ([.smp] ++ ((.rd :: List.replicate 44 .smp) ++ ([.rd] ++ ([.rd] ++ [])))) := by decide +kernel

theorem commitB_follows : Follows ProgB.commitB (opsOf (levsB P17B) (commitPartB P17B)) := by
  rw [commitB_ops, Lvm6.Subfield32.Deployed.commitB_eq]
  exact Follows.bind' ⟨rfl, rfl⟩ fun _ ↦ Follows.bind' ⟨rfl, fun _ ↦ rfl⟩ fun _ ↦
    Follows.bind' (follows_grp6 _ _) fun _ ↦ Follows.bind' ⟨rfl, fun _ ↦ rfl⟩ fun _ ↦
      Follows.bind' ⟨rfl, fun _ ↦ rfl⟩ fun _ ↦ rfl


theorem follows (hO : Lvm6.Subfield32.Deployed.OpsDBEq) (Ti : Ty.TInst6) (bytes : List UInt8) :
    Follows (prog Ti bytes) (opsOf (levsB P17B) (sched6B P17B)) := by
  rw [scheduleParts]
  unfold prog rest
  exact Follows.bind' (Ty.fp_e2Read.follows) fun _ ↦ Follows.bind' commitB_follows fun c ↦
    Follows.bind' (phaseFollows _ _ _ _) fun o ↦ Follows.bind' (ringPhaseB_follows P17B _ _ _) fun cl ↦
    whirPB_follows hO cl

/-- **Retired leader fact**: the leader's three levels open `tPB i` positions. True at the leader's schedule; false at FORMAT-HPQ2's schedule (CN-FMT), so it is kept only as a named `Prop` for the retired leader chain
(level 2 opens `9`, the leader's `finB` `16`). -/
def LadBtB : Prop := Lvm6.Subfield32.Deployed.midB0L.L.t = tPB Lvm6.Subfield32.Deployed.midB0L.i ∧
    Lvm6.Subfield32.Deployed.midB1.L.t = tPB Lvm6.Subfield32.Deployed.midB1.i ∧
    Lvm6.Subfield32.Deployed.finB.Fv.t = tPB 2

/-- A two-point interface opens `t i` positions. -/
theorem qlen_tailP2 {t : ℕ → ℕ} {n n' m' : ℕ} (L : Lvm6.Whir.TailIface E2 n n' m') (ht wd i TO TQ : ℕ) (vals)
    (hL : L.t = t i) : QLen t (Lvm6.Whir.tailP2 L Lvm6.Whir.chalE2T ht wd i TO TQ vals) := by
  unfold Lvm6.Whir.tailP2
  exact QLen.bind' (qlen_of_follows (Lvm6.Whir.follows_readFs _) (Lvm6.Whir.noOpn_rep _ _ fun _ h ↦ by cases h))
    fun _ ↦ QLen.bind' (qlen_of_follows (os := [.cap ht wd]) ⟨rfl, rfl⟩ (noOpn_of _ rfl))
    fun _ ↦ QLen.bind' (qlen_of_follows (os := [.smp]) ⟨rfl, fun _ ↦ rfl⟩ (noOpn_of _ rfl))
    fun _ ↦ QLen.bind' (qlen_of_follows (Lvm6.Subfield32.Deployed.follows_grpT _ _) (Lvm6.Whir.noOpn_grp _))
    fun _ ↦ QLen.bind' (qlen_of_follows Lvm6.Whir.follows_readF (noOpn_of _ rfl))
    fun _ ↦ QLen.bind' (qlen_of_follows Lvm6.Whir.follows_readF (noOpn_of _ rfl))
    fun _ ↦ QLen.bind' (QLen.bind' (qlen_of_follows (Lvm6.Subfield32.Deployed.follows_grpT _ _) (Lvm6.Whir.noOpn_grp _))
      fun _ ↦ QLen.bind' (show QLen t (VerifierProgram.queryOpenings i _) from
        ⟨List.length_ofFn.trans hL, fun _ ↦ trivial⟩) fun _ ↦ trivial)
    fun _ ↦ QLen.bind' (qlen_of_follows Lvm6.Whir.follows_readF (noOpn_of _ rfl))
    fun _ ↦ QLen.bind' (by unfold VerifierProgram.require; split <;> trivial)
    fun _ ↦ trivial

theorem qlen_ladPS_mid {t : ℕ → ℕ} {n ℓ n' ℓ' : ℕ} (M : Lvm6.Whir.MidLvS E2 Lvm6.Subfield32.Deployed.WtE n ℓ n' ℓ')
    (rest : Lvm6.Whir.LadS E2 Lvm6.Subfield32.Deployed.WtE n' ℓ') (ht : M.L.t = t M.i)
    (hrest : ∀ w σ, QLen t (Lvm6.Whir.ladPS Lvm6.Subfield32.Deployed.WtE Lvm6.Whir.chalE2T rest w σ))
    (w : Lvm6.Subfield32.Deployed.WtE.Wt (0 + ℓ)) (σ : E2) :
    QLen t (Lvm6.Whir.ladPS Lvm6.Subfield32.Deployed.WtE Lvm6.Whir.chalE2T (.mid M rest) w σ) :=
  QLen.bind' (qlen_of_follows (Lvm6.Subfield32.Deployed.follows_roundsPT M.Tf ℓ) (Lvm6.Whir.noOpn_rounds ℓ)) fun _ ↦
    QLen.bind' (qlen_tailP2 M.L M.ht M.wd M.i M.TO M.TQ _ ht) fun _ ↦ hrest _ _

theorem qlen_ladPS_finEIS {t : ℕ → ℕ} (TF TQ b : ℕ) (pl : Lvm6.Whir.PLv) (i κ ℓ h kq t' c : ℕ) (hκ : κ < 64)
    (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64) (hh : h ≤ 64) (hc : 0 < c) (hch : c * h ≤ 128) (ht : t' ≤ (kq + 1) * c)
    (h4 : (Lvm6.Subfield32.Deployed.finEOfIS TF TQ b pl i κ ℓ h kq t' c hκ hℓ hℓ' hh hc hch ht).Fv.t = t i)
    (w : Lvm6.Subfield32.Deployed.WtE.Wt (0 + ℓ)) (σ : E2) :
    QLen t (Lvm6.Whir.ladPS Lvm6.Subfield32.Deployed.WtE Lvm6.Whir.chalE2T
      (.fin (Lvm6.Subfield32.Deployed.finEOfIS TF TQ b pl i κ ℓ h kq t' c hκ hℓ hℓ' hh hc hch ht)) w σ) :=
  QLen.bind' (qlen_of_follows (Lvm6.Subfield32.Deployed.follows_roundsPT TF ℓ) (Lvm6.Whir.noOpn_rounds ℓ)) fun _ ↦
    QLen.bind' (qlen_of_follows (Lvm6.Whir.follows_readFs (2 ^ κ + ℓ)) (Lvm6.Whir.noOpn_rep _ _ fun _ h ↦ by cases h))
    fun _ ↦ QLen.bind' (qlen_of_follows (show Follows Lvm6.Whir.chalE2.sep [Op.smp] from ⟨rfl, fun _ ↦ rfl⟩)
      (noOpn_of [Op.smp] rfl)) fun _ ↦
    QLen.bind' (qlen_of_follows (Lvm6.Subfield32.Deployed.follows_grpT TQ kq) (Lvm6.Whir.noOpn_grp _)) fun _ ↦
    QLen.bind' (show QLen t (VerifierProgram.queryOpenings i _) from
      ⟨List.length_ofFn.trans h4, fun _ ↦ trivial⟩) fun _ ↦
    qlen_ite (fun _ ↦ trivial) fun _ ↦ trivial

theorem qlen_finB (hT : LadBtB) (w : Lvm6.Subfield32.Deployed.WtE.Wt (0 + 4)) (σ : E2) :
    QLen tPB (Lvm6.Whir.ladPS Lvm6.Subfield32.Deployed.WtE Lvm6.Whir.chalE2T (.fin Lvm6.Subfield32.Deployed.finB) w σ) :=
  qlen_ladPS_finEIS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hT.2.2 w σ

/-- **The shape-B opening opens `tPB i` positions.** -/
theorem qlen_whirPB (hT : LadBtB) (cl : (List E2 → E2) × E2) : QLen tPB (Lvm6.Subfield32.Deployed.whirPB cl) :=
  qlen_ladPS_mid Lvm6.Subfield32.Deployed.midB0L _ hT.1 (fun _ _ ↦ qlen_ladPS_mid Lvm6.Subfield32.Deployed.midB1 _ hT.2.1
    (fun w σ ↦ qlen_finB hT w σ) _ _) _ _

theorem qlenOf {α : Type} {t : ℕ → ℕ} {p : VerifierProgram α} {os : List Op} (h : Follows p os)
    (ho : noOpnB os = true) : QLen t p := qlen_of_follows h (noOpn_of _ ho)

theorem qlen_commitB : QLen tPB ProgB.commitB := by
  have h := commitB_follows
  have ho := commitNoOpen
  generalize ProgB.commitB = p at h ⊢
  generalize opsOf (levsB P17B) (commitPartB P17B) = os at h ho
  exact qlenOf h ho

theorem qlen_ringB (fin : StackClaim6) (st : List StackClaim6) : QLen tPB (ProgB.ringPhaseB P17B fin st) := by
  have h := ringPhaseB_follows P17B (levsB P17B) fin st
  have ho := ringNoOpen
  generalize ProgB.ringPhaseB P17B fin st = q at h ⊢
  generalize opsOf (levsB P17B) (ringPartB P17B) = os at h ho
  exact qlenOf h ho


theorem qlenPhase (Ti : Ty.TInst6) (x : Hdr) (y : E2) : QLen tPB (openingPhase Ti x y) :=
  qlenOf (phaseFollows (levsB P17B) Ti x y) phaseNoOpen

theorem qlenRest (hT : LadBtB) (Ti : Ty.TInst6) (x : Hdr) (y : E2) (c0 c1 : StackClaim6) : QLen tPB (rest Ti x y c0 c1) := by
  unfold rest
  exact QLen.bind' (qlenPhase _ _ _) fun _ ↦ QLen.bind' (qlen_ringB _ _) fun cl ↦ qlen_whirPB hT cl

theorem qlen (hT : LadBtB) (Ti : Ty.TInst6) (bytes : List UInt8) : QLen tPB (prog Ti bytes) := by
  unfold prog
  exact QLen.bind' (show QLen tPB e2Read from QLen.bind' (fun _ ↦ trivial) (fun _ ↦ trivial)) fun _ ↦
    QLen.bind' qlen_commitB fun _ ↦ qlenRest hT _ _ _ _ _

end Lvm6.KBB.Four
