-- New for H6 (shape B, helper L1f): shape B's knowledge certificate `KB` on `schemeBU (ΦU hB) vk P₂ (ok₂ vk)` into
-- the final relation: `kcertOfInv` (as the deployed `kcertU`) with the composed specification `specB` of `progB`
-- (static facts from `staticOk6 base6` and L1d's `tabsB` lemmas), no luck, and the extraction map
-- `witOfB (hdrView P17B x) (pick6 IDB h)`; the extraction goes through L1d's node theorem `nodeB` (the header check
-- `ok₂` gives `capInB`, `b = 1`, the node statement and the key).
import Lvm6VBRef
import Lvm6VBFollow
import Lvm6NodeBThm
import Lvm6CertExt
import Lvm6PhBTabStatic

/-!
# Shape B's knowledge certificate

* `staticB`: `StaticB` of the deployed instance at every header.
* **`SIB`**: `specB` at the deployed instance, at `εI6`; `noGrindB`.
* `hdrB_of_ok`: what `ok₂` gives of the header view; **`extractB`**: the extraction through `nodeB`.
* **`KB`**, `KB_ε`, `KB_εB`, `KB_ext`, `KB_B`.
-/

set_option autoImplicit false

namespace Lvm6.VB

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.T Lvm6.Cert
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.X (pick6)
open Lvm6.Ty (phiVarsE)
open scoped NNReal ENNReal

/-- The doubled tables' and a guarded base's static facts, at an accumulator of length 43 (stated for any base:
at the concrete `base6` the projections of `StaticOk6` blow up the elaborator). -/
theorem staticG {B : V.TyBase6} (h : V.staticOk6 B = true) (acc : List E2 × E2) (ha : acc.1.length = phiVarsE) :
    PhB.StaticB B.Ti V.tabsB acc :=
  ⟨NodeB.tabsB_τL, ⟨(V.staticOk6_ok h).lay, (V.staticOk6_ok h).one⟩, (V.staticOk6_ok h).maps, ha, PhBTab.tabsB_sc,
    PhBTab.tabsB_layOk, PhBTab.tabsB_keys, PhBTab.tabsB_fix, PhBTab.tabsB_lin, PhBTab.tabsB_μBus⟩

/-- The deployed instance's static facts at every header. -/
theorem staticB (hB : V.staticOk6 V.base6 = true) (x : List UInt8) :
    PhB.StaticB (V.iBdep (hdrView P17B x)).Ti (V.iBdep (hdrView P17B x)).tabs (V.iBdep (hdrView P17B x)).acc :=
  staticG hB _ (V.accFix_len _)

/-- **The phase specification of shape B's program** at the deployed instance (`specB`, at `εI6`). -/
noncomputable def SIB (hB : V.staticOk6 V.base6 = true) (x : List UInt8) :
    Spec (P₂ x) (fun h ↦ h = []) (fun b h ↦ b = true → ExtB (V.iBdep (hdrView P17B x)) h ∧ RGB h)
      ((εI6 : ℝ≥0) : ℝ≥0∞) 0 0 :=
  (specB V.iBdep x (staticB hB x)).mono (fun _ h ↦ h) (fun _ _ h ↦ h) εI6_eq.ge le_rfl le_rfl

theorem followsP₂ (x : List UInt8) : Follows (P₂ x) (opsOf (levsB P17B) (sched6B P17B)) :=
  progB_follows V.iBdep (tyB V.iBdep) x

theorem noGrindP₂ (x : List UInt8) : VerifierProgram.NoGrind (P₂ x) :=
  @Follows.noGrind Bool (P₂ x) (opsOf (levsB P17B) (sched6B P17B)) (followsP₂ x)

theorem hngOf (P : List UInt8 → VerifierProgram Bool) (hP : ∀ x, (P x).NoGrind) :
    ∀ x h, (P x).Reachable h → grindBits h = 0 := fun x _ hr => reach_grindBits (hP x) hr

private theorem nodeStmt_of_hdr (h : Hdr) (hb : h.b = 1) :
    stmtOf h = nodeStmt h.c' (leafStmt h.h h.n.toNat) := by
  have hne : h.b ≠ 0 := fun he => (by decide : (1 : UInt64) ≠ 0) (hb.symm.trans he)
  simp only [stmtOf, if_neg hne, leafStmtF_eq, nodeStmtF_eq]

private theorem stmtOk_eq (h : Hdr) (c : Digest) (ok : stmtOk c h = true) :
    c = stmtOf h := by
  unfold stmtOk at ok
  exact of_decide_eq_true (p := c = stmtOf h) ok

private theorem hdrView_nodeBit (sh : Shape) (x : List UInt8)
    (h : (Lvm.u64At ⟨x.toArray⟩ 8 == 1) = true) : (hdrView sh x).b = 1 := by
  change rdU64 x 8 = 1
  exact (rdU64_eq_one x 8).mpr (Nat.eq_of_beq_eq_true h)

private theorem hdrB_of_checks (sh : Shape) (cap hdrok : Bool) {vk c : Digest} {x : List UInt8}
    (spec : hdrok = true →
      HdrWF sh (hdrView sh x) ∧ stmtOk c (hdrView sh x) = true ∧ (hdrView sh x).vk = vk)
    (hok : (cap && (Lvm.u64At ⟨x.toArray⟩ 8 == 1) && hdrok) = true) :
    cap = true ∧ (hdrView sh x).b = 1 ∧
      c = nodeStmt (hdrView sh x).c' (leafStmt (hdrView sh x).h (hdrView sh x).n.toNat) ∧
      (hdrView sh x).vk = vk ∧ (hdrView sh x).accIn.1.length = sh.phiVars := by
  obtain ⟨hfields, hhdr⟩ := Bool.and_eq_true_iff.mp hok
  obtain ⟨hcap, hb1⟩ := Bool.and_eq_true_iff.mp hfields
  obtain ⟨hwf, hst, hvk⟩ := spec hhdr
  have hb := hdrView_nodeBit sh x hb1
  have hc := stmtOk_eq (hdrView sh x) c hst
  exact ⟨hcap, hb, hc.trans (nodeStmt_of_hdr (hdrView sh x) hb), hvk, hwf.pt_len⟩

/-- **What the header check gives**: `capInB`, a node header (`b = 1`) of statement `c`, key `vk`, 43 point
coordinates. -/
theorem hdrB_of_ok {vk c : Digest} {x : List UInt8} (hok : ok₂ vk c x = true) :
    PhBTab.capInB = true ∧ (hdrView P17B x).b = 1 ∧
      c = nodeStmt (hdrView P17B x).c' (leafStmt (hdrView P17B x).h (hdrView P17B x).n.toNat) ∧
      (hdrView P17B x).vk = vk ∧ (hdrView P17B x).accIn.1.length = phiVarsE := by
  apply hdrB_of_checks P17B PhBTab.capInB
    (V.hdrOkWithM Cert.magicB leafStmt nodeStmt (toVB P17B).nStar vk c ⟨x.toArray⟩)
  · intro hhdr
    unfold V.hdrOkWithM at hhdr
    exact hdrView_of_checks P17B vk c x hhdr
  · exact hok

/-- **The extraction**: an accepted shape-B history with the specification's facts gives a witness of the final
relation (L1d's `nodeB` at the pinned candidate). -/
theorem extractB (hB : V.staticOk6 V.base6 = true) (vk : Digest) {c : Digest} {x : List UInt8} {h : List Ev} (hok : ok₂ vk c x = true)
    (hE : ExtB (V.iBdep (hdrView P17B x)) h) :
    Rel (accV (VScU3 VSB) vk) c (XB.witOfB (hdrView P17B x) (pick6 Whir.IDB h)) := by
  obtain ⟨hp, q, hq, pB, hlen, hS, ⟨hτ, hTG⟩, hA⟩ := hE
  obtain ⟨hcap, hb, hc, hvk, hx⟩ := hdrB_of_ok hok
  have hpick : pick6 Whir.IDB h = q := Cert.pick6_eq (I := Whir.IDBc) hp hq
  rw [hpick]
  exact NodeB.nodeB hB hcap VSB vk c (hdrView P17B x) q hc hvk hb hx ⟨pB, hlen, hS, hTG, hA⟩

/-- `schemeBU`'s header check (for a check variable: unfolding the concrete `ok₂` evaluates `capInB`). -/
theorem ok_schemeBU (Φ : Phases) (vk : Digest) (P : List UInt8 → VerifierProgram Bool)
    (ok' : Digest → List UInt8 → Bool) (c : Digest) (x : List UInt8) : (schemeBU Φ vk P ok').ok c x = ok' c x := rfl

set_option maxRecDepth 4000 in
/-- **The certificate for any program** with shape B's specification that never grinds (stated for a program
variable: hypotheses `(P₂ x).NoGrind`/`Reachable` at the concrete `P₂` make the elaborator evaluate `progB`). -/
noncomputable def KBg (P : List UInt8 → VerifierProgram Bool)
    (SI : ∀ x, Spec (P x) (fun h ↦ h = []) (fun b h ↦ b = true → ExtB (V.iBdep (hdrView P17B x)) h ∧ RGB h)
      ((εI6 : ℝ≥0) : ℝ≥0∞) 0 0)
    (hF : ∀ x, Follows (P x) (opsOf (levsB P17B) (sched6B P17B))) (hB : V.staticOk6 V.base6 = true) (vk : Digest) :
    KCert (schemeBU (ΦU hB) vk P (ok₂ vk)) (Rel (accV (VScU3 VSB) vk)) :=
  kcertOfInv (S := schemeBU (ΦU hB) vk P (ok₂ vk)) (εI := εI6) (εL := 0)
    (Ext := fun x h ↦ ExtB (V.iBdep (hdrView P17B x)) h ∧ RGB h) SI zero_le_εI6
    (hngOf P fun x ↦ @Follows.noGrind Bool (P x) _ (hF x)) (fun _ _ ↦ False) (fun _ ↦ not_false) (fun _ _ _ _ ↦ not_false)
    (fun _ _ _ _ _ ↦ not_false) (fun _ _ _ _ _ ↦ by rw [esc_of_forall (fun _ => not_false)]; exact zero_le)
    (by simpa using εI6_lt_one) (fun _ (x : List UInt8) h ↦ XB.witOfB (hdrView P17B x) (pick6 Whir.IDB h))
    (fun {c x _} hok _ _ hE _ _ ↦ extractB hB vk ((ok_schemeBU (ΦU hB) vk P (ok₂ vk) c x).symm.trans hok)
      (And.left hE))

/-- **Shape B's knowledge certificate** into the final relation. -/
noncomputable def KB (hB : V.staticOk6 V.base6 = true) (vk : Digest) :
    KCert (schemeBU (ΦU hB) vk P₂ (ok₂ vk)) (Rel (accV (VScU3 VSB) vk)) :=
  KBg P₂ (SIB hB) followsP₂ hB vk

theorem KB_ε (hB : V.staticOk6 V.base6 = true) (vk : Digest) : (KB hB vk).ε ≤ (K0 hB VSB vk).ε := by
  show (0 : ℝ≥0) ≤ _
  exact zero_le

set_option maxRecDepth 4000 in
theorem KB_εB_eq (hB : V.staticOk6 V.base6 = true) (vk : Digest) : (KB hB vk).εB = εI6 + 0 := rfl

theorem K0_εB_eq (hB : V.staticOk6 V.base6 = true) (vk : Digest) : (K0 hB VSB vk).εB = εI6 + 0 := rfl

theorem KB_εB (hB : V.staticOk6 V.base6 = true) (vk : Digest) : (KB hB vk).εB ≤ (K0 hB VSB vk).εB := by
  rw [KB_εB_eq, K0_εB_eq]

theorem KB_ext (hB : V.staticOk6 V.base6 = true) (vk : Digest) (c : Digest) (x : List UInt8) (h : List Ev) :
    (KB hB vk).ext c x h = XB.witOfB (hdrView P17B x) (pick6 Whir.IDB h) := rfl

theorem KB_B (hB : V.staticOk6 V.base6 = true) (vk : Digest) (x : List UInt8) (h : List Ev) : (KB hB vk).B x h = (¬ (SIB hB x).D [] h ∨ False) := rfl

end Lvm6.VB
