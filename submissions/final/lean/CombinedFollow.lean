-- Schedule conformance (`progB_follows`) and query-length bound (`progB_qlen`) for `Subfield32.SpecB.progB`
-- (`A3b`: `M = 21` / `M_32 = 22`, zero `p_B`, `256 B` `2p` L0, `Phi_two` (`Ti0` + `Ti1`), `W = h31` `E(13)`,
-- `4×8` `Ring32` 13 draws, WHIR `[26, 26, 25]` `q = [21, 15, 13]`).
import CombinedChain
import Lvm6XBFront
import Lvm6LenRun
import Lvm6LenP18

set_option autoImplicit false

namespace Lvm6.Subfield32.Snd

open RecursionFast LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile Lvm.E2V
open LeanVM.Protocol.Whir.Sound
open Lvm6.Tower32 (FrobBundle32)
open Lvm6.XB (tPB)

theorem opsB_split (L : List V.Lev) : opsOf L (sched6B P17B) =
    opsOf L (commitPartB P17B) ++ (opsOf L (spongePartB P17B) ++
      (opsOf L P17B.subT.typed ++ (opsOf L P17B.subT.bus ++
        (opsOf L (ringPartB P17B) ++ opsOf L (openPartB P17B))))) := by
  simp only [sched6B, opsOf_append, List.append_assoc]

theorem commitB_ops : opsOf (levsB P17B) (commitPartB P17B) =
    [.cap 26 32] ++ ((.rd :: List.replicate 44 .smp) ++ ([.rd] ++ ([.rd] ++ []))) := by decide +kernel

theorem commitB_follows : Follows ProgB.commitB (opsOf (levsB P17B) (commitPartB P17B)) := by
  rw [commitB_ops, Lvm6.Subfield32.Deployed.commitB_eq]
  exact Follows.bind' ⟨rfl, rfl⟩ fun _ ↦
    Follows.bind' (follows_grp6 _ _) fun _ ↦ Follows.bind' ⟨rfl, fun _ ↦ rfl⟩ fun _ ↦
      Follows.bind' ⟨rfl, fun _ ↦ rfl⟩ fun _ ↦ rfl

/-- **The shape-B program follows `sched6B P17B`** at `levsB P17B` (zero `p_B`, Direct-Frobenius + Merged-W). -/
theorem progB_follows (iB : Hdr → ProgB.InstB) (tyC : Hdr → PhB.OutB → List StackClaim6) (x : List UInt8) :
    Follows (Lvm6.Subfield32.SpecB.progB iB tyC x) (opsOf (levsB P17B) (sched6B P17B)) := by
  rw [opsB_split]
  unfold Lvm6.Subfield32.SpecB.progB Lvm6.Subfield32.SpecB.restB
  rw [show opsOf (levsB P17B) (ringPartB P17B) ++ opsOf (levsB P17B) (openPartB P17B) =
      [] ++ (opsOf (levsB P17B) (ringPartB P17B) ++ opsOf (levsB P17B) (openPartB P17B)) from rfl]
  exact Follows.bind' commitB_follows fun c0 ↦
    Follows.bind' (SPB.spongeBodyB_follows _) fun s ↦ Follows.bind' (PhB.typedProgB_follows _ _ _ _ _ _) fun o ↦
      Follows.bind' (frobEndB_follows _ s.spClaim o) fun fb ↦
        Follows.bind' (follows_require _) fun _ ↦ Follows.bind' (ringPhaseB_follows P17B _ fb _) fun cl ↦
          Lvm6.Subfield32.Deployed.whirPB_follows cl

theorem ladB_tB : Lvm6.Subfield32.Deployed.midB0L.L.t = tPB Lvm6.Subfield32.Deployed.midB0L.i ∧
    Lvm6.Subfield32.Deployed.midB1.L.t = tPB Lvm6.Subfield32.Deployed.midB1.i ∧
    Lvm6.Subfield32.Deployed.finB.Fv.t = tPB 2 := by
  decide +kernel

/-- A two-point interface (`open-before-lam`) opens `t i` positions. -/
theorem qlen_tailP2 {t : ℕ → ℕ} {n n' m' : ℕ} (L : Lvm6.Whir.TailIface E2 n n' m')
    (ht wd i TO TQ TLam nBind : ℕ) (rowBind : List (List K) → List E2) (vals)
    (hL : L.t = t i) : QLen t (Lvm6.Whir.tailP2 L Lvm6.Whir.chalE2T ht wd i TO TQ TLam nBind rowBind vals) := by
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
    fun _ ↦ QLen.bind' (qlen_of_follows (Lvm6.Whir.follows_readFs _) (Lvm6.Whir.noOpn_rep _ _ fun _ h ↦ by cases h))
    fun _ ↦ QLen.bind' (by unfold VerifierProgram.require; split <;> trivial)
    fun _ ↦ QLen.bind' (qlen_of_follows (os := [.smp]) ⟨rfl, fun _ ↦ rfl⟩ (noOpn_of _ rfl))
    fun _ ↦ QLen.bind' (qlen_of_follows (Lvm6.Subfield32.Deployed.follows_grpT _ _) (Lvm6.Whir.noOpn_grp _))
    fun _ ↦ trivial

theorem qlen_ladPS_mid {t : ℕ → ℕ} {n ℓ n' ℓ' : ℕ} (M : Lvm6.Whir.MidLvS E2 Lvm6.Subfield32.Deployed.WtE n ℓ n' ℓ')
    (rest : Lvm6.Whir.LadS E2 Lvm6.Subfield32.Deployed.WtE n' ℓ') (ht : M.L.t = t M.i)
    (hrest : ∀ w σ, QLen t (Lvm6.Whir.ladPS Lvm6.Subfield32.Deployed.WtE Lvm6.Whir.chalE2T rest w σ))
    (w : Lvm6.Subfield32.Deployed.WtE.Wt (0 + ℓ)) (σ : E2) :
    QLen t (Lvm6.Whir.ladPS Lvm6.Subfield32.Deployed.WtE Lvm6.Whir.chalE2T (.mid M rest) w σ) :=
  QLen.bind' (qlen_of_follows (Lvm6.Subfield32.Deployed.follows_roundsPT M.Tf ℓ) (Lvm6.Whir.noOpn_rounds ℓ)) fun _ ↦
    QLen.bind' (qlen_tailP2 M.L M.ht M.wd M.i M.TO M.TQ M.TLam M.nBind M.rowBind _ ht) fun _ ↦ hrest _ _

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

theorem noOpn_partsB :
    noOpnB (opsOf (levsB P17B) (commitPartB P17B)) = true ∧
    noOpnB (opsOf (levsB P17B) (spongePartB P17B)) = true ∧
    noOpnB (opsOf (levsB P17B) (P17B.subT.typed ++ P17B.subT.bus)) = true ∧
    noOpnB (opsOf (levsB P17B) (ringPartB P17B)) = true := by
  decide +kernel

theorem qlenOf {α : Type} {t : ℕ → ℕ} {p : VerifierProgram α} {os : List Op} (h : Follows p os)
    (ho : noOpnB os = true) : QLen t p := qlen_of_follows h (noOpn_of _ ho)

theorem qlen_commitB : QLen tPB ProgB.commitB := by
  have h := commitB_follows
  have ho := noOpn_partsB.1
  generalize ProgB.commitB = p at h ⊢
  generalize opsOf (levsB P17B) (commitPartB P17B) = os at h ho
  exact qlenOf h ho

theorem qlen_spongeB : QLen tPB SPB.spongeBodyB := by
  have h := SPB.spongeBodyB_follows (levsB P17B)
  have ho := noOpn_partsB.2.1
  generalize SPB.spongeBodyB = p at h ⊢
  generalize opsOf (levsB P17B) (spongePartB P17B) = os at h ho
  exact qlenOf h ho

theorem qlen_typedB (Ti0 Ti1 : Ty.TInst6) (pwA pwB : ℕ → Lvm.FK) (acc : List E2 × E2) :
    QLen tPB (PhB.typedProgB Ti0 Ti1 pwA pwB acc) := by
  have h := PhB.typedProgB_follows Ti0 Ti1 pwA pwB acc (levsB P17B)
  have ho : noOpnB (opsOf (levsB P17B) subTB.typed) = true := by decide +kernel
  generalize PhB.typedProgB Ti0 Ti1 pwA pwB acc = p at h ⊢
  generalize opsOf (levsB P17B) subTB.typed = os at h ho
  exact qlenOf h ho

theorem qlen_frobEndB (sp : KClaim E2 × KClaim E2) (o : PhB.OutB) : QLen tPB (ProgB.frobEndB sp o) := by
  have h := frobEndB_follows (levsB P17B) sp o
  have ho : noOpnB (opsOf (levsB P17B) P17B.subT.bus) = true := by decide +kernel
  generalize ProgB.frobEndB sp o = p at h ⊢
  generalize opsOf (levsB P17B) P17B.subT.bus = os at h ho
  exact qlenOf h ho

theorem qlen_ringB (fb : FrobBundle32) (st : List StackClaim6) :
    QLen tPB (ProgB.ringPhaseB P17B fb st) := by
  have h := ringPhaseB_follows P17B (levsB P17B) fb st
  have ho := noOpn_partsB.2.2.2
  generalize ProgB.ringPhaseB P17B fb st = q at h ⊢
  generalize opsOf (levsB P17B) (ringPartB P17B) = os at h ho
  exact qlenOf h ho

theorem qlen_require {t : ℕ → ℕ} (c : Prop) [Decidable c] : QLen t (VerifierProgram.require c) := by
  unfold VerifierProgram.require; split <;> trivial

private theorem qlen_restB_tail (fb : FrobBundle32) (st : List StackClaim6) :
    QLen tPB (VerifierProgram.require (1 + st.length ≤ P17B.J₀) >>= fun _ ↦
      ProgB.ringPhaseB P17B fb st >>= fun cl ↦ Lvm6.Subfield32.Deployed.whirPB cl) :=
  QLen.bind' (qlen_require _) fun _ ↦ QLen.bind' (qlen_ringB fb st) fun cl ↦ qlen_whirPB cl

private theorem qlen_restB (i : ProgB.InstB) (ty : PhB.OutB → List StackClaim6) (c0 c1 : StackClaim6) :
    QLen tPB (Lvm6.Subfield32.SpecB.restB i ty c0 c1) := by
  unfold Lvm6.Subfield32.SpecB.restB
  exact QLen.bind' qlen_spongeB fun s ↦ QLen.bind' (qlen_typedB _ _ _ _ _) fun o ↦
    QLen.bind' (qlen_frobEndB s.spClaim o) fun fb ↦ qlen_restB_tail fb _

/-- **The shape-B program's queries open `tPB i` positions.** -/
theorem progB_qlen (iB : Hdr → ProgB.InstB) (tyC : Hdr → PhB.OutB → List StackClaim6) (x : List UInt8) :
    QLen tPB (Lvm6.Subfield32.SpecB.progB iB tyC x) :=
  QLen.bind' qlen_commitB fun c ↦ qlen_restB _ _ c.1 c.2

end Lvm6.Subfield32.Snd
