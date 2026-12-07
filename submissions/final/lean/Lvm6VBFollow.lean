-- New for H6 (shape B, helper L1e): `followsB` (item 4): the shape-B program `ProgB.progB` performs exactly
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

namespace Lvm6.VB

open RecursionFast LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile Lvm.E2V
open LeanVM.Protocol.Whir.Sound
open Lvm6.Ty (phiVarsE)
open Lvm6.XB (tPB)

theorem opsB_split (L : List V.Lev) : opsOf L (sched6B P17B) =
    opsOf L [.E P17B.phiVars] ++ (opsOf L P17B.commitPart ++ (opsOf L P17B.spongePart ++
      (opsOf L (P17B.subT.typed ++ P17B.subT.bus) ++ ([] ++ (opsOf L P17B.ringPart ++ opsOf L P17B.openPart))))) := by
  simp only [sched6B, opsOf_append, List.append_assoc, List.nil_append]

theorem pBReads_ops : opsOf (levsB P17B) [.E P17B.phiVars] = List.replicate phiVarsE .rd := by decide +kernel

theorem commitB_ops : opsOf (levsB P17B) P17B.commitPart =
    [.cap 23 64] ++ ([.smp] ++ ((.rd :: List.replicate 23 .smp) ++ ([.rd] ++ []))) := by decide +kernel

theorem commitB_follows : Follows ProgB.commitB (opsOf (levsB P17B) P17B.commitPart) := by
  rw [commitB_ops, Whir.commitB_eq]
  exact Follows.bind' ⟨rfl, rfl⟩ fun _ ↦ Follows.bind' ⟨rfl, fun _ ↦ rfl⟩ fun _ ↦
    Follows.bind' (follows_grp6 _ _) fun _ ↦ Follows.bind' ⟨rfl, fun _ ↦ rfl⟩ fun _ ↦ rfl

/-- **The shape-B program follows `sched6B P17B`** at `levsB P17B`. -/
theorem progB_follows (iB : Hdr → ProgB.InstB) (tyC : Hdr → PhB.OutB → List StackClaim6) (x : List UInt8) :
    Follows (ProgB.progB iB tyC x) (opsOf (levsB P17B) (sched6B P17B)) := by
  rw [opsB_split, pBReads_ops]
  unfold ProgB.progB ProgB.restB
  exact Follows.bind' (Ty.fp_e2Reads phiVarsE).follows fun pB ↦ Follows.bind' commitB_follows fun c0 ↦
    Follows.bind' (SPB.spongeBodyB_follows _) fun s ↦ Follows.bind' (PhB.typedProgB_follows _ _ _ _ _ _ _) fun o ↦
      Follows.bind' (follows_require _) fun _ ↦ Follows.bind' (ringPhaseB_follows P17B _ _ _) fun cl ↦
        Whir.whirPB_follows cl

theorem midB0_t : (Whir.midEOf 18 Lvm6.Params17B.levels 0 17 5 23 14 4 21 8 43 5 22 (191450 - 4) true
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).L.t = tPB (Whir.midEOf 18 Lvm6.Params17B.levels 0 17 5 23 14 4 21 8 43 5 22 (191450 - 4) true
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).i := by
  decide +kernel

theorem ladB_tG : Whir.midG1.L.t = tPB Whir.midG1.i ∧ Whir.midG2.L.t = tPB Whir.midG2.i ∧
    Whir.finG.Fv.t = tPB 3 := by
  rw [Whir.midG1_eq, Whir.midG2_eq, Whir.finG_eq]
  decide +kernel

/-- **The shape-B opening opens `tPB i` positions.** -/
theorem qlen_whirPB (cl : (List E2 → E2) × E2) : QLen tPB (Whir.whirPB cl) := by
  unfold Whir.whirPB
  rw [V.ladB_lit]
  exact Whir.qlen_ladP_mid _ _ midB0_t (fun _ _ ↦ Whir.qlen_ladP_mid Whir.midG1 _ ladB_tG.1 (fun _ _ ↦
    Whir.qlen_ladP_mid Whir.midG2 _ ladB_tG.2.1 (fun w σ ↦ by
      have h3 := ladB_tG.2.2
      rw [Whir.finG_eq] at h3 ⊢
      exact Whir.qlen_ladP_finEI _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h3 w σ) _ _) _ _) _ _

theorem noOpn_partsB : noOpnB (opsOf (levsB P17B) [.E P17B.phiVars]) = true ∧
    noOpnB (opsOf (levsB P17B) P17B.commitPart) = true ∧ noOpnB (opsOf (levsB P17B) P17B.spongePart) = true ∧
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
  generalize opsOf (levsB P17B) P17B.commitPart = os at h ho
  exact qlenOf h ho

theorem qlen_spongeB : QLen tPB SPB.spongeBodyB := by
  have h := SPB.spongeBodyB_follows (levsB P17B)
  have ho := noOpn_partsB.2.2.1
  generalize SPB.spongeBodyB = p at h ⊢
  generalize opsOf (levsB P17B) P17B.spongePart = os at h ho
  exact qlenOf h ho

theorem qlen_typedB (Ti : Ty.TInst6) (pwA : ℕ → Lvm.FK) (pwB : E2 → ℕ → Lvm.FK) (tabs : List Lvm.M3.Tab)
    (acc : List E2 × E2) (pB : List E2) : QLen tPB (PhB.typedProgB Ti pwA pwB tabs acc pB) := by
  have h := PhB.typedProgB_follows Ti pwA pwB tabs acc pB (levsB P17B)
  have ho : noOpnB (opsOf (levsB P17B) (subTB.typed ++ subTB.bus)) = true := by decide +kernel
  generalize PhB.typedProgB Ti pwA pwB tabs acc pB = p at h ⊢
  generalize opsOf (levsB P17B) (subTB.typed ++ subTB.bus) = os at h ho
  exact qlenOf h ho

theorem qlen_ringB (s : SliceClaim) (st : List StackClaim6) : QLen tPB (ProgB.ringPhaseB P17B s st) := by
  have h := ringPhaseB_follows P17B (levsB P17B) s st
  have ho := noOpn_partsB.2.2.2.2
  generalize ProgB.ringPhaseB P17B s st = p at h ⊢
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
      QLen.bind' (hr _ _) fun _ ↦ hw _

end Lvm6.VB
