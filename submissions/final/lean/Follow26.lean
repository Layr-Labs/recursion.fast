import Full26
import Chain26
import Lvm6VBFollow
import Subfield32TwinVTwBW

import Lvm6VBChain
import Lvm6FXLen
import Lvm6XBFront

set_option autoImplicit false

set_option maxHeartbeats 4200000
set_option maxRecDepth 150000
namespace Lvm6.Subfield32.Snd.B26
open Lvm6.VB

open RecursionFast LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile Lvm.E2V
open LeanVM.Protocol.Whir.Sound
open Lvm6.Ty (phiVarsE)
abbrev tPB := _root_.Wide.Front.tPBwide

theorem opsB_split (L : List V.Lev) : opsOf L (sched6B _root_.Wide.P17Bwide) =
    opsOf L [.E _root_.Wide.P17Bwide.phiVars] ++ (opsOf L (commitPartB _root_.Wide.P17Bwide) ++ (opsOf L (spongePartB _root_.Wide.P17Bwide) ++
      (opsOf L (_root_.Wide.P17Bwide.subT.typed ++ _root_.Wide.P17Bwide.subT.bus) ++ ([] ++ (opsOf L _root_.Wide.P17Bwide.ringPart ++ opsOf L (openPartB _root_.Wide.P17Bwide)))))) := by
  simp only [sched6B, opsOf_append, List.append_assoc, List.nil_append]

theorem pBReads_ops : opsOf (levsB _root_.Wide.P17Bwide) [.E _root_.Wide.P17Bwide.phiVars] = List.replicate phiVarsE .rd := by decide +kernel

theorem commitB_ops : opsOf (levsB _root_.Wide.P17Bwide) (commitPartB _root_.Wide.P17Bwide) =
    [.cap 26 64] ++ ([.smp] ++ ((.rd :: List.replicate 46 .smp) ++ ([.rd] ++ ([.rd] ++ [])))) := by decide +kernel

theorem commitB_follows : Follows ProgB.commitWide (opsOf (levsB _root_.Wide.P17Bwide) (commitPartB _root_.Wide.P17Bwide)) := by
  rw [commitB_ops, Lvm6.Subfield32.Deployed.B26.commitB_eq]
  exact Follows.bind' ⟨rfl, rfl⟩ fun _ ↦ Follows.bind' ⟨rfl, fun _ ↦ rfl⟩ fun _ ↦
    Follows.bind' (follows_grp6 _ _) fun _ ↦ Follows.bind' ⟨rfl, fun _ ↦ rfl⟩ fun _ ↦
      Follows.bind' ⟨rfl, fun _ ↦ rfl⟩ fun _ ↦ rfl

/-- **The shape-B program follows `sched6B _root_.Wide.P17Bwide`** at `levsB _root_.Wide.P17Bwide`. -/
theorem progB_follows (iB : Hdr → ProgB.InstB) (tyC : Hdr → PhB.OutB → List StackClaim6) (x : List UInt8) :
    Follows (Lvm6.Subfield32.SpecB.B26.progB iB tyC x) (opsOf (levsB _root_.Wide.P17Bwide) (sched6B _root_.Wide.P17Bwide)) := by
  rw [opsB_split, pBReads_ops]
  unfold Lvm6.Subfield32.SpecB.B26.progB Lvm6.Subfield32.SpecB.B26.restB
  exact Follows.bind' (Ty.fp_e2Reads phiVarsE).follows fun pB ↦ Follows.bind' commitB_follows fun c0 ↦
    Follows.bind' (SPB.spongeBodyB_follows _) fun s ↦ Follows.bind' (PhB.typedProgB_follows _ _ _ _ _ _ _) fun o ↦
      Follows.bind' (follows_require _) fun _ ↦ Follows.bind' (ringPhaseB_follows _root_.Wide.P17Bwide _ _ _ _) fun cl ↦
        Lvm6.Subfield32.Deployed.B26.whirPB_follows cl

theorem ladB_tB : Lvm6.Subfield32.Deployed.B26.midB0L.L.t = tPB Lvm6.Subfield32.Deployed.B26.midB0L.i ∧ Lvm6.Subfield32.Deployed.B26.midB1.L.t = tPB Lvm6.Subfield32.Deployed.B26.midB1.i ∧
    Lvm6.Subfield32.Deployed.B26.finB.Fv.t = tPB 2 := by
  decide +kernel

/-- A two-point interface opens `t i` positions. -/
theorem qlen_tailP2 {t : ℕ → ℕ} {n n' m' : ℕ} (L : Lvm6.Whir.TailIface E2 n n' m') (ht wd i TO TQ : ℕ) (vals)
    (hL : L.t = t i) : QLen t (Lvm6.Whir.tailP2 L Lvm6.Whir.chalE2T ht wd i TO TQ vals) := by
  unfold Lvm6.Whir.tailP2
  exact QLen.bind' (qlen_of_follows (Lvm6.Whir.follows_readFs _) (Lvm6.Whir.noOpn_rep _ _ fun _ h ↦ by cases h))
    fun _ ↦ QLen.bind' (qlen_of_follows (os := [.cap ht wd]) ⟨rfl, rfl⟩ (noOpn_of _ rfl))
    fun _ ↦ QLen.bind' (qlen_of_follows (os := [.smp]) ⟨rfl, fun _ ↦ rfl⟩ (noOpn_of _ rfl))
    fun _ ↦ QLen.bind' (qlen_of_follows (Lvm6.Whir.follows_grpT _ _) (Lvm6.Whir.noOpn_grp _))
    fun _ ↦ QLen.bind' (qlen_of_follows Lvm6.Whir.follows_readF (noOpn_of _ rfl))
    fun _ ↦ QLen.bind' (qlen_of_follows Lvm6.Whir.follows_readF (noOpn_of _ rfl))
    fun _ ↦ QLen.bind' (qlen_of_follows (Lvm6.Whir.follows_grpT _ _) (Lvm6.Whir.noOpn_grp _))
    fun _ ↦ QLen.bind' (show QLen t (VerifierProgram.queryOpenings i _) from
      ⟨List.length_ofFn.trans hL, fun _ ↦ trivial⟩)
    fun _ ↦ trivial

theorem qlen_ladPS_mid {t : ℕ → ℕ} {n ℓ n' ℓ' : ℕ} (M : Lvm6.Whir.MidLvS E2 Lvm6.Subfield32.Deployed.WtE n ℓ n' ℓ')
    (rest : Lvm6.Whir.LadS E2 Lvm6.Subfield32.Deployed.WtE n' ℓ') (ht : M.L.t = t M.i)
    (hrest : ∀ w σ, QLen t (Lvm6.Whir.ladPS Lvm6.Subfield32.Deployed.WtE Lvm6.Whir.chalE2T rest w σ)) (w : Lvm6.Subfield32.Deployed.WtE.Wt (0 + ℓ)) (σ : E2) :
    QLen t (Lvm6.Whir.ladPS Lvm6.Subfield32.Deployed.WtE Lvm6.Whir.chalE2T (.mid M rest) w σ) :=
  QLen.bind' (qlen_of_follows (Lvm6.Whir.follows_roundsPT M.Tf ℓ) (Lvm6.Whir.noOpn_rounds ℓ)) fun _ ↦
    QLen.bind' (qlen_tailP2 M.L M.ht M.wd M.i M.TO M.TQ _ ht) fun _ ↦ hrest _ _

theorem qlen_ladPS_finEIS {t : ℕ → ℕ} (TF TQ b : ℕ) (pl : Lvm6.Whir.PLv) (i κ ℓ h kq t' c : ℕ) (hκ : κ < 64)
    (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64) (hh : h ≤ 64) (hc : 0 < c) (hch : c * h ≤ 128) (ht : t' ≤ (kq + 1) * c)
    (h4 : (Lvm6.Subfield32.Deployed.finEOfIS TF TQ b pl i κ ℓ h kq t' c hκ hℓ hℓ' hh hc hch ht).Fv.t = t i) (w : Lvm6.Subfield32.Deployed.WtE.Wt (0 + ℓ))
    (σ : E2) :
    QLen t (Lvm6.Whir.ladPS Lvm6.Subfield32.Deployed.WtE Lvm6.Whir.chalE2T
      (.fin (Lvm6.Subfield32.Deployed.finEOfIS TF TQ b pl i κ ℓ h kq t' c hκ hℓ hℓ' hh hc hch ht)) w σ) :=
  QLen.bind' (qlen_of_follows (Lvm6.Whir.follows_roundsPT TF ℓ) (Lvm6.Whir.noOpn_rounds ℓ)) fun _ ↦
    QLen.bind' (qlen_of_follows (Lvm6.Whir.follows_readFs (2 ^ κ + ℓ)) (Lvm6.Whir.noOpn_rep _ _ fun _ h ↦ by cases h))
    fun _ ↦ QLen.bind' (qlen_of_follows (show Follows Lvm6.Whir.chalE2.sep [Op.smp] from ⟨rfl, fun _ ↦ rfl⟩)
      (noOpn_of [Op.smp] rfl)) fun _ ↦
    QLen.bind' (qlen_of_follows (Lvm6.Whir.follows_grpT TQ kq) (Lvm6.Whir.noOpn_grp _)) fun _ ↦
    QLen.bind' (show QLen t (VerifierProgram.queryOpenings i _) from
      ⟨List.length_ofFn.trans h4, fun _ ↦ trivial⟩) fun _ ↦
    qlen_ite (fun _ ↦ qlen_of_follows (Lvm6.Whir.follows_sumP 2 _ _ κ [] _) (Lvm6.Whir.noOpn_sum κ)) fun _ ↦ trivial

theorem qlen_finB (w : Lvm6.Subfield32.Deployed.WtE.Wt (0 + 5)) (σ : E2) :
    QLen tPB (Lvm6.Whir.ladPS Lvm6.Subfield32.Deployed.WtE Lvm6.Whir.chalE2T (.fin Lvm6.Subfield32.Deployed.B26.finB) w σ) :=
  qlen_ladPS_finEIS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ladB_tB.2.2 w σ

/-- **The shape-B opening opens `tPB i` positions.** -/
theorem qlen_whirPB (cl : (List E2 → E2) × E2) : QLen tPB (Lvm6.Subfield32.Deployed.B26.whirPB cl) :=
  qlen_ladPS_mid Lvm6.Subfield32.Deployed.B26.midB0L _ ladB_tB.1 (fun _ _ ↦ qlen_ladPS_mid Lvm6.Subfield32.Deployed.B26.midB1 _ ladB_tB.2.1
    (fun w σ ↦ qlen_finB w σ) _ _) _ _

theorem noOpn_partsB : noOpnB (opsOf (levsB _root_.Wide.P17Bwide) [.E _root_.Wide.P17Bwide.phiVars]) = true ∧
    noOpnB (opsOf (levsB _root_.Wide.P17Bwide) (commitPartB _root_.Wide.P17Bwide)) = true ∧ noOpnB (opsOf (levsB _root_.Wide.P17Bwide) (spongePartB _root_.Wide.P17Bwide)) = true ∧
    noOpnB (opsOf (levsB _root_.Wide.P17Bwide) (_root_.Wide.P17Bwide.subT.typed ++ _root_.Wide.P17Bwide.subT.bus)) = true ∧
    noOpnB (opsOf (levsB _root_.Wide.P17Bwide) _root_.Wide.P17Bwide.ringPart) = true := by
  decide +kernel

theorem qlen_e2Reads {t : ℕ → ℕ} : ∀ n, QLen t (e2Reads n)
  | 0 => trivial
  | n + 1 => QLen.bind' (fun _ ↦ trivial) fun _ ↦ QLen.bind' (qlen_e2Reads n) fun _ ↦ trivial

theorem qlenOf {α : Type} {t : ℕ → ℕ} {p : VerifierProgram α} {os : List Op} (h : Follows p os)
    (ho : noOpnB os = true) : QLen t p := qlen_of_follows h (noOpn_of _ ho)

theorem qlen_commitB : QLen tPB ProgB.commitWide := by
  have h := commitB_follows
  have ho := noOpn_partsB.2.1
  generalize ProgB.commitWide = p at h ⊢
  generalize opsOf (levsB _root_.Wide.P17Bwide) (commitPartB _root_.Wide.P17Bwide) = os at h ho
  exact qlenOf h ho

theorem qlen_spongeB : QLen tPB SPB.spongeBodyB := by
  have h := SPB.spongeBodyB_follows (levsB _root_.Wide.P17Bwide)
  change Follows SPB.spongeBodyB (opsOf (levsB _root_.Wide.P17Bwide) (spongePartB _root_.Wide.P17Bwide)) at h
  have ho := noOpn_partsB.2.2.1
  generalize SPB.spongeBodyB = p at h ⊢
  generalize opsOf (levsB _root_.Wide.P17Bwide) (spongePartB _root_.Wide.P17Bwide) = os at h ho
  exact qlenOf h ho

theorem qlen_typedB (Ti : Ty.TInst6) (pwA : ℕ → Lvm.FK) (pwB : E2 → ℕ → Lvm.FK) (tabs : List Lvm.M3.Tab)
    (acc : List E2 × E2) (pB : List E2) : QLen tPB (PhB.typedProgB Ti pwA pwB tabs acc pB) := by
  have h := PhB.typedProgB_follows Ti pwA pwB tabs acc pB (levsB _root_.Wide.P17Bwide)
  have ho : noOpnB (opsOf (levsB _root_.Wide.P17Bwide) (subTB.typed ++ subTB.bus)) = true := by decide +kernel
  generalize PhB.typedProgB Ti pwA pwB tabs acc pB = p at h ⊢
  generalize opsOf (levsB _root_.Wide.P17Bwide) (subTB.typed ++ subTB.bus) = os at h ho
  exact qlenOf h ho

theorem qlen_ringB (s p : SliceClaim) (st : List StackClaim6) : QLen tPB (ProgB.ringPhaseB _root_.Wide.P17Bwide s p st) := by
  have h := ringPhaseB_follows _root_.Wide.P17Bwide (levsB _root_.Wide.P17Bwide) s p st
  have ho := noOpn_partsB.2.2.2.2
  generalize ProgB.ringPhaseB _root_.Wide.P17Bwide s p st = q at h ⊢
  generalize opsOf (levsB _root_.Wide.P17Bwide) _root_.Wide.P17Bwide.ringPart = os at h ho
  exact qlenOf h ho

theorem qlen_require {t : ℕ → ℕ} (c : Prop) [Decidable c] : QLen t (VerifierProgram.require c) := by
  unfold VerifierProgram.require; split <;> trivial

/-- **The shape-B program's queries open `tPB i` positions.** -/
theorem progB_qlen (iB : Hdr → ProgB.InstB) (tyC : Hdr → PhB.OutB → List StackClaim6) (x : List UInt8) :
    QLen tPB (Lvm6.Subfield32.SpecB.B26.progB iB tyC x) := by
  unfold Lvm6.Subfield32.SpecB.B26.progB Lvm6.Subfield32.SpecB.B26.restB
  have hc := qlen_commitB
  have hs := qlen_spongeB
  have ht := qlen_typedB
  have hr := qlen_ringB
  have hw := qlen_whirPB
  generalize phiVarsE = n
  exact QLen.bind' (qlen_e2Reads n) fun _ ↦ QLen.bind' hc fun _ ↦ QLen.bind' hs fun _ ↦
    QLen.bind' (ht _ _ _ _ _ _) fun _ ↦ QLen.bind' (qlen_require _) fun _ ↦
      QLen.bind' (hr _ _ _) fun _ ↦ hw _

end Lvm6.Subfield32.Snd.B26
