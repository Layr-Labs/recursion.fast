-- Schedule conformance (`progB_follows`) and query-length bound (`progB_qlen`) for `Subfield32.SpecB.progB`
-- (`M = 22`, `CONV-CROWN-24`, zero Hotwire, zero mini-bus, `rf7`: the typed sumchecks ride the sponge core, `rf6`:
-- the Frobenius switch on the bus, the one-draw batch).
import CombinedChain
import Subfield32TwinVTwBW
import Lvm6XBFront
import Lvm6LenRun
import Lvm6LenP18

/-!
# `followsB` (`M = 22`, `CONV-CROWN-24`)

* `opsB_split`, `commitB_follows`, `pBReads_ops`; **`progB_follows`**.
* `qlen_tailP2`, `qlen_ladPS_mid`, `qlen_ladPS_finEIS`, `qlen_whirPB` (`whirPB` opens `tPB i` positions),
  `qlen_e2Reads`, `qlen_commitB`, `qlen_spongeB`, `qlen_typedB`, `qlen_ringB`, `qlen_require`, `restB_qlen`,
  **`progB_qlen`**.
-/

set_option autoImplicit false

namespace Lvm6.Subfield32.Snd

open RecursionFast LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile Lvm.E2V
open LeanVM.Protocol.Whir.Sound
open Lvm6.Ty (phiVarsE)
open Lvm6.XB (tPB)

def legacySched (sh : Shape) : List V.Item :=
  [.E sh.phiVars] ++ commitPartB sh ++ legacyPartB sh ++ sh.subT.typed ++ sh.subT.bus ++ ringPartB sh ++ openPartB sh

theorem opsB_split (L : List V.Lev) : opsOf L (legacySched P17B) =
    opsOf L [.E P17B.phiVars] ++ (opsOf L (commitPartB P17B) ++ (opsOf L (legacyPartB P17B) ++
      (opsOf L P17B.subT.typed ++ (opsOf L P17B.subT.bus ++
        (opsOf L (ringPartB P17B) ++ opsOf L (openPartB P17B)))))) := by
  simp only [legacySched, opsOf_append, List.append_assoc]

theorem pBReads_ops : opsOf (levsB P17B) [.E P17B.phiVars] = List.replicate phiVarsE .rd := by decide +kernel

theorem commitB_ops : opsOf (levsB P17B) (commitPartB P17B) =
    [.cap 23 64] ++ ([.smp] ++ ((.rd :: List.replicate 44 .smp) ++ ([.rd] ++ ([.rd] ++ [])))) := by decide +kernel

theorem commitB_follows : Follows ProgB.commitB (opsOf (levsB P17B) (commitPartB P17B)) := by
  rw [commitB_ops, Lvm6.Subfield32.Deployed.commitB_eq]
  exact Follows.bind' ⟨rfl, rfl⟩ fun _ ↦ Follows.bind' ⟨rfl, fun _ ↦ rfl⟩ fun _ ↦
    Follows.bind' (follows_grp6 _ _) fun _ ↦ Follows.bind' ⟨rfl, fun _ ↦ rfl⟩ fun _ ↦
      Follows.bind' ⟨rfl, fun _ ↦ rfl⟩ fun _ ↦ rfl

/-- **The shape-B program follows `legacySched P17B`** at `levsB P17B`. -/
theorem progB_follows (iB : Hdr → ProgB.InstB) (tyC : Hdr → PhB.OutB → List StackClaim6) (x : List UInt8) :
    Follows (Lvm6.Subfield32.SpecB.progB iB tyC x) (opsOf (levsB P17B) (legacySched P17B)) := by
  rw [opsB_split, pBReads_ops]
  unfold Lvm6.Subfield32.SpecB.progB Lvm6.Subfield32.SpecB.restB
  rw [show opsOf (levsB P17B) (ringPartB P17B) ++ opsOf (levsB P17B) (openPartB P17B) =
      [] ++ (opsOf (levsB P17B) (ringPartB P17B) ++ opsOf (levsB P17B) (openPartB P17B)) from rfl]
  exact Follows.bind' (Ty.fp_e2Reads phiVarsE).follows fun pB ↦ Follows.bind' commitB_follows fun c0 ↦
    Follows.bind' (SPB.spongeBodyR_follows _) fun s ↦ Follows.bind' (PhB.typedEndB_follows _ _ _ _ _ _ _) fun o ↦
      Follows.bind' (ProgB.frobEndB_follows _ _ _) fun fin ↦
        Follows.bind' (follows_require _) fun _ ↦ Follows.bind' (ringPhaseB_follows P17B _ _ _) fun cl ↦
          Lvm6.Subfield32.Deployed.whirPB_follows cl

theorem ladB_tB : Lvm6.Subfield32.Deployed.midB0L.L.t = tPB Lvm6.Subfield32.Deployed.midB0L.i ∧
    Lvm6.Subfield32.Deployed.midB1.L.t = tPB Lvm6.Subfield32.Deployed.midB1.i ∧
    Lvm6.Subfield32.Deployed.finB.Fv.t = tPB 2 := by
  decide +kernel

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

theorem qlen_finB (w : Lvm6.Subfield32.Deployed.WtE.Wt (0 + 4)) (σ : E2) :
    QLen tPB (Lvm6.Whir.ladPS Lvm6.Subfield32.Deployed.WtE Lvm6.Whir.chalE2T (.fin Lvm6.Subfield32.Deployed.finB) w σ) :=
  qlen_ladPS_finEIS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ladB_tB.2.2 w σ

/-- **The shape-B opening opens `tPB i` positions.** -/
theorem qlen_whirPB (cl : (List E2 → E2) × E2) : QLen tPB (Lvm6.Subfield32.Deployed.whirPB cl) :=
  qlen_ladPS_mid Lvm6.Subfield32.Deployed.midB0L _ ladB_tB.1 (fun _ _ ↦ qlen_ladPS_mid Lvm6.Subfield32.Deployed.midB1 _ ladB_tB.2.1
    (fun w σ ↦ qlen_finB w σ) _ _) _ _

theorem noOpn_partsB : noOpnB (opsOf (levsB P17B) [.E P17B.phiVars]) = true ∧
    noOpnB (opsOf (levsB P17B) (commitPartB P17B)) = true ∧ noOpnB (opsOf (levsB P17B) (legacyPartB P17B)) = true ∧
    noOpnB (opsOf (levsB P17B) P17B.subT.typed) = true ∧
    noOpnB (opsOf (levsB P17B) P17B.subT.bus) = true ∧
    noOpnB (opsOf (levsB P17B) (ringPartB P17B)) = true := by
  decide +kernel

theorem qlen_e2Reads {t : ℕ → ℕ} : ∀ n, QLen t (e2Reads n)
  | 0 => trivial
  | n + 1 => QLen.bind' (fun _ ↦ trivial) fun _ ↦ QLen.bind' (qlen_e2Reads n) fun _ ↦ trivial

theorem qlenOf {α : Type} {t : ℕ → ℕ} {p : VerifierProgram α} {os : List Op} (h : Follows p os)
    (ho : noOpnB os = true) : QLen t p := qlen_of_follows h (noOpn_of _ ho)

theorem qlen_commitB : QLen tPB ProgB.commitB := by
  have h := commitB_follows
  have ho := noOpn_partsB.2.1
  generalize ProgB.commitB = p at h ⊢
  generalize opsOf (levsB P17B) (commitPartB P17B) = os at h ho
  exact qlenOf h ho

theorem qlen_spongeB : QLen tPB SPB.spongeBodyR := by
  have h := SPB.spongeBodyR_follows (levsB P17B)
  have ho := noOpn_partsB.2.2.1
  generalize SPB.spongeBodyR = p at h ⊢
  generalize opsOf (levsB P17B) (legacyPartB P17B) = os at h ho
  exact qlenOf h ho

theorem qlen_typedB (Ti : Ty.TInst6) (pwA : ℕ → Lvm.FK) (pwB : E2 → ℕ → Lvm.FK)
    (acc : List E2 × E2) (pB : List E2) (ro : Lvm6.Ride.RideOut) :
    QLen tPB (PhB.typedEndB Ti pwA pwB acc pB ro) := by
  have h := PhB.typedEndB_follows Ti pwA pwB acc pB ro (levsB P17B)
  have ho : noOpnB (opsOf (levsB P17B) subTB.typed) = true := by decide +kernel
  generalize PhB.typedEndB Ti pwA pwB acc pB ro = p at h ⊢
  generalize opsOf (levsB P17B) subTB.typed = os at h ho
  exact qlenOf h ho

theorem qlen_frobB (sp w : BitClaim) : QLen tPB (ProgB.frobEndB sp w) := by
  have h := ProgB.frobEndB_follows sp w (levsB P17B)
  have ho : noOpnB (opsOf (levsB P17B) subTB.bus) = true := by decide +kernel
  generalize ProgB.frobEndB sp w = p at h ⊢
  generalize opsOf (levsB P17B) subTB.bus = os at h ho
  exact qlenOf h ho

theorem qlen_ringB (fin : StackClaim6) (st : List StackClaim6) : QLen tPB (ProgB.ringPhaseB P17B fin st) := by
  have h := ringPhaseB_follows P17B (levsB P17B) fin st
  have ho := noOpn_partsB.2.2.2.2.2
  generalize ProgB.ringPhaseB P17B fin st = q at h ⊢
  generalize opsOf (levsB P17B) (ringPartB P17B) = os at h ho
  exact qlenOf h ho

theorem qlen_require {t : ℕ → ℕ} (c : Prop) [Decidable c] : QLen t (VerifierProgram.require c) := by
  unfold VerifierProgram.require; split <;> trivial

/-- **The shape-B program after `p_B` and the commitment opens `tPB i` positions** (the sponge body with the typed
riders, the typed end, the Frobenius switch, the batch, the opening). -/
theorem restB_qlen (i : ProgB.InstB) (ty : PhB.OutB → List StackClaim6) (pB : List E2) (c0 c1 : StackClaim6) :
    QLen tPB (Lvm6.Subfield32.SpecB.restB i ty pB c0 c1) := by
  unfold Lvm6.Subfield32.SpecB.restB
  have hs := qlen_spongeB
  have ht := qlen_typedB i.Ti i.pwA (i.pwB pB) i.acc pB
  have hf := qlen_frobB
  have hr := qlen_ringB
  have hw := qlen_whirPB
  generalize SPB.spongeBodyR = sp at hs ⊢
  generalize PhB.typedEndB i.Ti i.pwA (i.pwB pB) i.acc pB = te at ht ⊢
  exact QLen.bind' hs fun s ↦ QLen.bind' (ht s.2) fun _ ↦ QLen.bind' (hf _ _) fun _ ↦
    QLen.bind' (qlen_require _) fun _ ↦ QLen.bind' (hr _ _) fun _ ↦ hw _

/-- **The shape-B program's queries open `tPB i` positions.** -/
theorem progB_qlen (iB : Hdr → ProgB.InstB) (tyC : Hdr → PhB.OutB → List StackClaim6) (x : List UInt8) :
    QLen tPB (Lvm6.Subfield32.SpecB.progB iB tyC x) := by
  unfold Lvm6.Subfield32.SpecB.progB
  have hc := qlen_commitB
  have hr := restB_qlen
  generalize phiVarsE = n
  exact QLen.bind' (qlen_e2Reads n) fun _ ↦ QLen.bind' hc fun _ ↦ hr _ _ _ _ _

end Lvm6.Subfield32.Snd
