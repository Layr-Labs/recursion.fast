-- New for H6 (shape B, helper L1e); C12 (H+): `followsB` (item 4): the shape-B program `ProgB.progB` performs exactly
-- `opsOf (levsB P17B) (sched6B P17B)` and its queries open `tPB i` positions (`QLen tPB`), every instance map.
import Lvm6VBChain
import Lvm6FXLen
import Lvm6XBFront

/-!
# `followsB`

* `opsB_split`, `commitB_follows`, `pBReads_follows`; **`progB_follows`**.
* `qlen_tailP2`, `qlen_ladPS_mid`, `qlen_ladPS_finEIS`, `qlen_whirPB` (`whirPB` opens `tPB i` positions), `qlen_e2Reads`, `qlen_commitB`, `qlen_spongeB`, `qlen_typedB`,
  `qlen_ringB`, `qlen_require`, **`progB_qlen`**.
-/

set_option autoImplicit false

namespace Lvm6.VB

open RecursionFast LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile Lvm.E2V
open LeanVM.Protocol.Whir.Sound
open Lvm6.Ty (phiVarsE)
open Lvm6.XB (tPB)

theorem opsB_split (L : List V.Lev) : opsOf L (sched6B P17B) =
    opsOf L [.E P17B.phiVars] ++ (opsOf L (commitPartB P17B) ++ (opsOf L (spongePartB P17B) ++
      (opsOf L (P17B.subT.typed ++ P17B.subT.bus) ++ ([] ++ (opsOf L P17B.ringPart ++ opsOf L (openPartB P17B)))))) := by
  simp only [sched6B, opsOf_append, List.append_assoc, List.nil_append]

theorem pBReads_ops : opsOf (levsB P17B) [.E P17B.phiVars] = List.replicate phiVarsE .rd := by decide +kernel

theorem commitB_ops : opsOf (levsB P17B) (commitPartB P17B) =
    [.cap 23 64] ++ ([.smp] ++ ((.rd :: List.replicate 46 .smp) ++ ([.rd] ++ ([.rd] ++ [])))) := by decide +kernel

theorem commitB_follows : Follows ProgB.commitB (opsOf (levsB P17B) (commitPartB P17B)) := by
  rw [commitB_ops, Whir.commitB_eq]
  exact Follows.bind' ⟨rfl, rfl⟩ fun _ ↦ Follows.bind' ⟨rfl, fun _ ↦ rfl⟩ fun _ ↦
    Follows.bind' (follows_grp6 _ _) fun _ ↦ Follows.bind' ⟨rfl, fun _ ↦ rfl⟩ fun _ ↦
      Follows.bind' ⟨rfl, fun _ ↦ rfl⟩ fun _ ↦ rfl

/-- **The shape-B program follows `sched6B P17B`** at `levsB P17B`. -/
theorem progB_follows (iB : Hdr → ProgB.InstB) (tyC : Hdr → PhB.OutB → List StackClaim6) (x : List UInt8) :
    Follows (ProgB.progB iB tyC x) (opsOf (levsB P17B) (sched6B P17B)) := by
  rw [opsB_split, pBReads_ops]
  unfold ProgB.progB ProgB.restB
  exact Follows.bind' (Ty.fp_e2Reads phiVarsE).follows fun pB ↦ Follows.bind' commitB_follows fun c0 ↦
    Follows.bind' (SPB.spongeBodyB_follows _) fun s ↦ Follows.bind' (PhB.typedProgB_follows _ _ _ _ _ _ _) fun o ↦
      Follows.bind' (follows_require _) fun _ ↦ Follows.bind' (ringPhaseB_follows P17B _ _ _ _) fun cl ↦
        Whir.whirPB_follows cl

theorem ladB_tB : Lvm6.midB0L.L.t = tPB Lvm6.midB0L.i ∧ Lvm6.midB1.L.t = tPB Lvm6.midB1.i ∧
    Lvm6.finB.Fv.t = tPB 2 := by
  decide +kernel

/-- A two-point interface opens `t i` positions. -/
theorem qlen_tailP2 {t : ℕ → ℕ} {n n' m' : ℕ} (L : Whir.TailIface E2 n n' m') (ht wd i TO TQ : ℕ) (vals)
    (hL : L.t = t i) : QLen t (Whir.tailP2 L Whir.chalE2T ht wd i TO TQ vals) := by
  unfold Whir.tailP2
  exact QLen.bind' (qlen_of_follows (Whir.follows_readFs _) (Whir.noOpn_rep _ _ fun _ h ↦ by cases h))
    fun _ ↦ QLen.bind' (qlen_of_follows (os := [.cap ht wd]) ⟨rfl, rfl⟩ (noOpn_of _ rfl))
    fun _ ↦ QLen.bind' (qlen_of_follows (os := [.smp]) ⟨rfl, fun _ ↦ rfl⟩ (noOpn_of _ rfl))
    fun _ ↦ QLen.bind' (qlen_of_follows (Whir.follows_grpT _ _) (Whir.noOpn_grp _))
    fun _ ↦ QLen.bind' (qlen_of_follows Whir.follows_readF (noOpn_of _ rfl))
    fun _ ↦ QLen.bind' (qlen_of_follows Whir.follows_readF (noOpn_of _ rfl))
    fun _ ↦ QLen.bind' (qlen_of_follows (Whir.follows_grpT _ _) (Whir.noOpn_grp _))
    fun _ ↦ QLen.bind' (show QLen t (VerifierProgram.queryOpenings i _) from
      ⟨List.length_ofFn.trans hL, fun _ ↦ trivial⟩)
    fun _ ↦ trivial

theorem qlen_ladPS_mid {t : ℕ → ℕ} {n ℓ n' ℓ' : ℕ} (M : Whir.MidLvS E2 Whir.WtE n ℓ n' ℓ')
    (rest : Whir.LadS E2 Whir.WtE n' ℓ') (ht : M.L.t = t M.i)
    (hrest : ∀ w σ, QLen t (Whir.ladPS Whir.WtE Whir.chalE2T rest w σ)) (w : Whir.WtE.Wt (0 + ℓ)) (σ : E2) :
    QLen t (Whir.ladPS Whir.WtE Whir.chalE2T (.mid M rest) w σ) :=
  QLen.bind' (qlen_of_follows (Whir.follows_roundsPT M.Tf ℓ) (Whir.noOpn_rounds ℓ)) fun _ ↦
    QLen.bind' (qlen_tailP2 M.L M.ht M.wd M.i M.TO M.TQ _ ht) fun _ ↦ hrest _ _

theorem qlen_ladPS_finEIS {t : ℕ → ℕ} (TF TQ b : ℕ) (pl : Whir.PLv) (i κ ℓ h kq t' c : ℕ) (hκ : κ < 64)
    (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64) (hh : h ≤ 64) (hc : 0 < c) (hch : c * h ≤ 128) (ht : t' ≤ (kq + 1) * c)
    (h4 : (Whir.finEOfIS TF TQ b pl i κ ℓ h kq t' c hκ hℓ hℓ' hh hc hch ht).Fv.t = t i) (w : Whir.WtE.Wt (0 + ℓ))
    (σ : E2) :
    QLen t (Whir.ladPS Whir.WtE Whir.chalE2T
      (.fin (Whir.finEOfIS TF TQ b pl i κ ℓ h kq t' c hκ hℓ hℓ' hh hc hch ht)) w σ) :=
  QLen.bind' (qlen_of_follows (Whir.follows_roundsPT TF ℓ) (Whir.noOpn_rounds ℓ)) fun _ ↦
    QLen.bind' (qlen_of_follows (Whir.follows_readFs (2 ^ κ + ℓ)) (Whir.noOpn_rep _ _ fun _ h ↦ by cases h))
    fun _ ↦ QLen.bind' (qlen_of_follows (show Follows Whir.chalE2.sep [Op.smp] from ⟨rfl, fun _ ↦ rfl⟩)
      (noOpn_of [Op.smp] rfl)) fun _ ↦
    QLen.bind' (qlen_of_follows (Whir.follows_grpT TQ kq) (Whir.noOpn_grp _)) fun _ ↦
    QLen.bind' (show QLen t (VerifierProgram.queryOpenings i _) from
      ⟨List.length_ofFn.trans h4, fun _ ↦ trivial⟩) fun _ ↦
    qlen_ite (fun _ ↦ qlen_of_follows (Whir.follows_sumP 2 _ _ κ [] _) (Whir.noOpn_sum κ)) fun _ ↦ trivial

theorem qlen_finB (w : Whir.WtE.Wt (0 + 5)) (σ : E2) :
    QLen tPB (Whir.ladPS Whir.WtE Whir.chalE2T (.fin Lvm6.finB) w σ) :=
  qlen_ladPS_finEIS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ladB_tB.2.2 w σ

/-- **The shape-B opening opens `tPB i` positions.** -/
theorem qlen_whirPB (cl : (List E2 → E2) × E2) : QLen tPB (Whir.whirPB cl) :=
  qlen_ladPS_mid Lvm6.midB0L _ ladB_tB.1 (fun _ _ ↦ qlen_ladPS_mid Lvm6.midB1 _ ladB_tB.2.1
    (fun w σ ↦ qlen_finB w σ) _ _) _ _

theorem noOpn_partsB : noOpnB (opsOf (levsB P17B) [.E P17B.phiVars]) = true ∧
    noOpnB (opsOf (levsB P17B) (commitPartB P17B)) = true ∧ noOpnB (opsOf (levsB P17B) (spongePartB P17B)) = true ∧
    noOpnB (opsOf (levsB P17B) (P17B.subT.typed ++ P17B.subT.bus)) = true ∧
    noOpnB (opsOf (levsB P17B) P17B.ringPart) = true := by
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

theorem qlen_spongeB : QLen tPB SPB.spongeBodyB := by
  have h := SPB.spongeBodyB_follows (levsB P17B)
  have ho := noOpn_partsB.2.2.1
  generalize SPB.spongeBodyB = p at h ⊢
  generalize opsOf (levsB P17B) (spongePartB P17B) = os at h ho
  exact qlenOf h ho

theorem qlen_typedB (Ti : Ty.TInst6) (pwA : ℕ → Lvm.FK) (pwB : E2 → ℕ → Lvm.FK) (tabs : List Lvm.M3.Tab)
    (acc : List E2 × E2) (pB : List E2) : QLen tPB (PhB.typedProgB Ti pwA pwB tabs acc pB) := by
  have h := PhB.typedProgB_follows Ti pwA pwB tabs acc pB (levsB P17B)
  have ho : noOpnB (opsOf (levsB P17B) (subTB.typed ++ subTB.bus)) = true := by decide +kernel
  generalize PhB.typedProgB Ti pwA pwB tabs acc pB = p at h ⊢
  generalize opsOf (levsB P17B) (subTB.typed ++ subTB.bus) = os at h ho
  exact qlenOf h ho

theorem qlen_ringB (s p : SliceClaim) (st : List StackClaim6) : QLen tPB (ProgB.ringPhaseB P17B s p st) := by
  have h := ringPhaseB_follows P17B (levsB P17B) s p st
  have ho := noOpn_partsB.2.2.2.2
  generalize ProgB.ringPhaseB P17B s p st = q at h ⊢
  generalize opsOf (levsB P17B) P17B.ringPart = os at h ho
  exact qlenOf h ho

theorem qlen_require {t : ℕ → ℕ} (c : Prop) [Decidable c] : QLen t (VerifierProgram.require c) := by
  unfold VerifierProgram.require; split <;> trivial

/-- **The shape-B program's queries open `tPB i` positions.** -/
theorem progB_qlen (iB : Hdr → ProgB.InstB) (tyC : Hdr → PhB.OutB → List StackClaim6) (x : List UInt8) :
    QLen tPB (ProgB.progB iB tyC x) := by
  unfold ProgB.progB ProgB.restB
  have hc := qlen_commitB
  have hs := qlen_spongeB
  have ht := qlen_typedB
  have hr := qlen_ringB
  have hw := qlen_whirPB
  generalize phiVarsE = n
  exact QLen.bind' (qlen_e2Reads n) fun _ ↦ QLen.bind' hc fun _ ↦ QLen.bind' hs fun _ ↦
    QLen.bind' (ht _ _ _ _ _ _) fun _ ↦ QLen.bind' (qlen_require _) fun _ ↦
      QLen.bind' (hr _ _ _) fun _ ↦ hw _

end Lvm6.VB
