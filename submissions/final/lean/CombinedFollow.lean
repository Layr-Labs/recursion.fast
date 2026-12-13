import DPackBTrace
import CombinedChain
import Subfield32TwinVTwBW
import Lvm6VBFollow
-- New for H6 (shape B, helper L1e); C12 (H+): `followsB` (item 4): the shape-B program `Lvm6.Subfield32.SpecB.progB` performs exactly
-- `opsOf (levsB P17B) (sched6B P17B)` and its queries open `tPB i` positions (`QLen tPB`), every instance map.
import Lvm6VBChain
import Lvm6FXLen
import Lvm6XBFront

/-!
# `followsB`

* `opsB_split`, `commitB_follows`, `pBReads_follows`; **`progB_follows`**.
* `qlen_whirPB` (`whirPB` opens `tPB i` positions), `qlen_e2Reads`, `qlen_commitB`, `qlen_spongeB`, `qlen_typedB`,
  `qlen_ringB`, `qlen_require`, **`progB_qlen`**.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1300000

namespace Lvm6.Subfield32.Snd
open Lvm6.VB

open RecursionFast LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile Lvm.E2V
open LeanVM.Protocol.Whir.Sound
open Lvm6.Ty (phiVarsE)
open Lvm6.XB (tPB)

theorem opsB_split (L : List V.Lev) : opsOf L (sched6B P17B) =
    opsOf L [.E P17B.phiVars] ++ (opsOf L P17B.commitPart ++ (opsOf L (spongePartB P17B) ++
      (opsOf L (P17B.subT.typed ++ P17B.subT.bus) ++ ([] ++ (opsOf L P17B.ringPart ++ opsOf L (openPartB P17B)))))) := by
  simp only [sched6B, opsOf_append, List.append_assoc, List.nil_append]

theorem pBReads_ops : opsOf (levsB P17B) [.E P17B.phiVars] = List.replicate phiVarsE .rd := by decide +kernel

theorem commitB_ops : opsOf (levsB P17B) P17B.commitPart =
    [.cap 23 64] ++ ([.smp] ++ ((.rd :: List.replicate 23 .smp) ++ ([.rd] ++ []))) := by decide +kernel

theorem commitB_follows : Follows ProgB.commitB (opsOf (levsB P17B) P17B.commitPart) := by
  rw [Lvm6.Subfield32.Snd.commitB_ops, Lvm6.Subfield32.Deployed.commitB_eq]
  exact Follows.bind' ⟨rfl, rfl⟩ fun _ ↦ Follows.bind' ⟨rfl, fun _ ↦ rfl⟩ fun _ ↦
    Follows.bind' (follows_grp6 _ _) fun _ ↦ Follows.bind' ⟨rfl, fun _ ↦ rfl⟩ fun _ ↦ rfl

/-- **The shape-B program follows `sched6B P17B`** at `levsB P17B`. -/
theorem progB_follows (iB : Hdr → ProgB.InstB) (tyC : Hdr → PhB.OutB → List StackClaim6) (x : List UInt8) :
    Follows (Lvm6.Subfield32.SpecB.progB iB tyC x) (opsOf (levsB P17B) (sched6B P17B)) := by
  rw [Lvm6.Subfield32.Snd.opsB_split, Lvm6.Subfield32.Snd.pBReads_ops]
  unfold Lvm6.Subfield32.SpecB.progB Lvm6.Subfield32.SpecB.restB
  exact Follows.bind' (Ty.fp_e2Reads phiVarsE).follows fun pB ↦ Follows.bind' Lvm6.Subfield32.Snd.commitB_follows fun c0 ↦
    Follows.bind' (SPB.spongeBodyB_follows _) fun s ↦ Follows.bind' (PhB.typedProgB_follows _ _ _ _ _ _ _) fun o ↦
      Follows.bind' (follows_require _) fun _ ↦ Follows.bind' (ringPhaseB_follows P17B _ _ _ _) fun cl ↦
        (Lvm6.Whir.opsDB_eq ▸ Lvm6.Subfield32.Deployed.PackB.follows cl)

theorem ladB_tB : Lvm6.Subfield32.Deployed.midB0L.L.t = tPB Lvm6.Subfield32.Deployed.midB0L.i ∧ Lvm6.Subfield32.Deployed.midB1.L.t = tPB Lvm6.Subfield32.Deployed.midB1.i ∧
    Lvm6.Subfield32.Deployed.finB.Fv.t = tPB 2 := by
  rw [Lvm6.Subfield32.Deployed.midB0L_eq, Lvm6.Subfield32.Deployed.midB1_eq, Lvm6.Subfield32.Deployed.finB_eq]
  decide +kernel

open _root_.Lvm6.Whir in
theorem qlen_tailPQ {t : ℕ → ℕ} {n n' m' : ℕ} (L : TailIface E2 n n' m') (ht wd i gO gQ : ℕ) (vals)
    (hL : L.t = t i) : QLen t (tailP L chalE2Q ht wd i gO gQ vals) := by
  unfold tailP
  exact QLen.bind' (qlen_of_follows (follows_readFsQ _) (noOpn_rep _ _ fun _ h ↦ by cases h))
    fun _ ↦ QLen.bind' (qlen_of_follows (os := [.cap ht wd]) ⟨rfl, rfl⟩ (noOpn_of _ rfl))
    fun _ ↦ QLen.bind' (qlen_of_follows (os := [.smp]) ⟨rfl, fun _ ↦ rfl⟩ (noOpn_of _ rfl))
    fun _ ↦ QLen.bind' (qlen_of_follows (follows_grp _ _) (noOpn_grp _))
    fun _ ↦ QLen.bind' (qlen_of_follows follows_readF (noOpn_of _ rfl))
    fun _ ↦ QLen.bind' (qlen_of_follows (follows_qry _ _) (noOpn_grp _))
    fun _ ↦ QLen.bind' (show QLen t (VerifierProgram.queryOpenings i _) from
      ⟨List.length_ofFn.trans hL, fun _ ↦ trivial⟩)
    fun _ ↦ trivial

theorem qlen_ladPB_mid {t : ℕ → ℕ} {n ℓ n' ℓ' : ℕ} (M : Whir.MidLv E2 Lvm6.Subfield32.Deployed.WtE n ℓ n' ℓ')
    (rest : Whir.Lad E2 Lvm6.Subfield32.Deployed.WtE n' ℓ') (ht : M.L.t = t M.i)
    (hrest : ∀ w σ, QLen t (Whir.ladPB Lvm6.Subfield32.Deployed.WtE Whir.chalE2Q rest w σ)) (w : Lvm6.Subfield32.Deployed.WtE.Wt (0 + ℓ)) (σ : E2) :
    QLen t (Whir.ladPB Lvm6.Subfield32.Deployed.WtE Whir.chalE2Q (.mid M rest) w σ) :=
  QLen.bind' (qlen_of_follows (Whir.follows_roundsQ M.g ℓ) (Whir.noOpn_rounds ℓ)) fun _ ↦
    QLen.bind' (Lvm6.Subfield32.Snd.qlen_tailPQ M.L M.ht M.wd M.i M.gO M.gQ _ ht) fun _ ↦ hrest _ _

theorem qlen_ladPB_finEI {t : ℕ → ℕ} (g : ℕ) (pl : Whir.PLv) (i κ ℓ h kq t' c gq : ℕ) (hκ : κ < 64) (hℓ : 1 ≤ ℓ)
    (hℓ' : ℓ ≤ 64) (hh : h ≤ 64) (hc : 0 < c) (hch : c * h ≤ 128) (ht : t' ≤ (kq + 1) * c)
    (h4 : (Lvm6.Subfield32.Deployed.finEOfIG g pl i κ ℓ h kq t' c gq hκ hℓ hℓ' hh hc hch ht).Fv.t = t i) (w : Lvm6.Subfield32.Deployed.WtE.Wt (0 + ℓ))
    (σ : E2) :
    QLen t (Whir.ladPB Lvm6.Subfield32.Deployed.WtE Whir.chalE2Q
      (.fin (Lvm6.Subfield32.Deployed.finEOfIG g pl i κ ℓ h kq t' c gq hκ hℓ hℓ' hh hc hch ht)) w σ) :=
  QLen.bind' (qlen_of_follows (Whir.follows_roundsQ g ℓ) (Whir.noOpn_rounds ℓ)) fun _ ↦
    QLen.bind' (qlen_of_follows (Whir.follows_readFsQ (2 ^ κ + ℓ)) (Whir.noOpn_rep _ _ fun _ h ↦ by cases h))
    fun _ ↦ QLen.bind' (qlen_of_follows (show Follows Whir.chalE2Q.sep [Op.smp] from ⟨rfl, fun _ ↦ rfl⟩)
      (noOpn_of [Op.smp] rfl)) fun _ ↦
    QLen.bind' (qlen_of_follows (Whir.follows_qry gq kq) (Whir.noOpn_grp _)) fun _ ↦
    QLen.bind' (show QLen t (VerifierProgram.queryOpenings i _) from
      ⟨List.length_ofFn.trans h4, fun _ ↦ trivial⟩) fun _ ↦
    qlen_ite (fun _ ↦ qlen_of_follows (Whir.follows_sumP 2 _ _ κ [] _) (Whir.noOpn_sum κ)) fun _ ↦ trivial

/-- **The shape-B opening opens `tPB i` positions.** -/
theorem qlen_whirPB (cl : (List E2 → E2) × E2) : QLen tPB (Lvm6.Subfield32.Deployed.PackB.program cl) := by
  unfold Lvm6.Subfield32.Deployed.PackB.program Lvm6.Subfield32.Deployed.PackB.shortLad
  refine QLen.bind' (qlen_of_follows (Whir.follows_roundP 11) (noOpn_of _ rfl)) fun _ ↦ ?_
  exact Lvm6.Subfield32.Snd.qlen_ladPB_mid Lvm6.Subfield32.Deployed.PackB.mid _ Lvm6.Subfield32.Snd.ladB_tB.1 (fun _ _ ↦ Lvm6.Subfield32.Snd.qlen_ladPB_mid Lvm6.Subfield32.Deployed.midB1 _ Lvm6.Subfield32.Snd.ladB_tB.2.1 (fun w σ ↦ by
    have h2 := Lvm6.Subfield32.Snd.ladB_tB.2.2
    rw [Lvm6.Subfield32.Deployed.finB_eq] at h2 ⊢
    exact Lvm6.Subfield32.Snd.qlen_ladPB_finEI _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h2 w σ) _ _) _ _

theorem noOpn_partsB : noOpnB (opsOf (levsB P17B) [.E P17B.phiVars]) = true ∧
    noOpnB (opsOf (levsB P17B) P17B.commitPart) = true ∧ noOpnB (opsOf (levsB P17B) (spongePartB P17B)) = true ∧
    noOpnB (opsOf (levsB P17B) (P17B.subT.typed ++ P17B.subT.bus)) = true ∧
    noOpnB (opsOf (levsB P17B) P17B.ringPart) = true := by
  decide +kernel

theorem qlen_e2Reads {t : ℕ → ℕ} : ∀ n, QLen t (e2Reads n)
  | 0 => trivial
  | n + 1 => QLen.bind' (fun _ ↦ trivial) fun _ ↦ QLen.bind' (Lvm6.Subfield32.Snd.qlen_e2Reads n) fun _ ↦ trivial

theorem qlenOf {α : Type} {t : ℕ → ℕ} {p : VerifierProgram α} {os : List Op} (h : Follows p os)
    (ho : noOpnB os = true) : QLen t p := qlen_of_follows h (noOpn_of _ ho)

theorem qlen_commitB : QLen tPB ProgB.commitB := by
  have h := Lvm6.Subfield32.Snd.commitB_follows
  have ho := Lvm6.Subfield32.Snd.noOpn_partsB.2.1
  generalize ProgB.commitB = p at h ⊢
  generalize opsOf (levsB P17B) P17B.commitPart = os at h ho
  exact Lvm6.Subfield32.Snd.qlenOf h ho

theorem qlen_spongeB : QLen tPB SPB.spongeBodyB := by
  have h := SPB.spongeBodyB_follows (levsB P17B)
  have ho := Lvm6.Subfield32.Snd.noOpn_partsB.2.2.1
  generalize SPB.spongeBodyB = p at h ⊢
  generalize opsOf (levsB P17B) (spongePartB P17B) = os at h ho
  exact Lvm6.Subfield32.Snd.qlenOf h ho

theorem qlen_typedB (Ti : Ty.TInst6) (pwA : ℕ → Lvm.FK) (pwB : E2 → ℕ → Lvm.FK) (tabs : List Lvm.M3.Tab)
    (acc : List E2 × E2) (pB : List E2) : QLen tPB (PhB.typedProgB Ti pwA pwB tabs acc pB) := by
  have h := PhB.typedProgB_follows Ti pwA pwB tabs acc pB (levsB P17B)
  have ho : noOpnB (opsOf (levsB P17B) (subTB.typed ++ subTB.bus)) = true := by decide +kernel
  generalize PhB.typedProgB Ti pwA pwB tabs acc pB = p at h ⊢
  generalize opsOf (levsB P17B) (subTB.typed ++ subTB.bus) = os at h ho
  exact Lvm6.Subfield32.Snd.qlenOf h ho

theorem qlen_ringB (s p : SliceClaim) (st : List StackClaim6) : QLen tPB (ProgB.ringPhaseB P17B s p st) := by
  have h := ringPhaseB_follows P17B (levsB P17B) s p st
  have ho := Lvm6.Subfield32.Snd.noOpn_partsB.2.2.2.2
  generalize ProgB.ringPhaseB P17B s p st = q at h ⊢
  generalize opsOf (levsB P17B) P17B.ringPart = os at h ho
  exact Lvm6.Subfield32.Snd.qlenOf h ho

theorem qlen_require {t : ℕ → ℕ} (c : Prop) [Decidable c] : QLen t (VerifierProgram.require c) := by
  unfold VerifierProgram.require; split <;> trivial

/-- **The shape-B program's queries open `tPB i` positions.** -/
theorem progB_qlen (iB : Hdr → ProgB.InstB) (tyC : Hdr → PhB.OutB → List StackClaim6) (x : List UInt8) :
    QLen tPB (Lvm6.Subfield32.SpecB.progB iB tyC x) := by
  unfold Lvm6.Subfield32.SpecB.progB Lvm6.Subfield32.SpecB.restB
  have hc := Lvm6.Subfield32.Snd.qlen_commitB
  have hs := Lvm6.Subfield32.Snd.qlen_spongeB
  have ht := Lvm6.Subfield32.Snd.qlen_typedB
  have hr := Lvm6.Subfield32.Snd.qlen_ringB
  have hw := Lvm6.Subfield32.Snd.qlen_whirPB
  generalize phiVarsE = n
  exact QLen.bind' (Lvm6.Subfield32.Snd.qlen_e2Reads n) fun _ ↦ QLen.bind' hc fun _ ↦ QLen.bind' hs fun _ ↦
    QLen.bind' (ht _ _ _ _ _ _) fun _ ↦ QLen.bind' (Lvm6.Subfield32.Snd.qlen_require _) fun _ ↦
      QLen.bind' (hr _ _ _) fun _ ↦ hw _

end Lvm6.Subfield32.Snd
