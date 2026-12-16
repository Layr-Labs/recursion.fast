import FocusWitness
import Lvm6XFront6
import Lvm6XBHist
import Lvm6UnionBSnd
import Lvm6XDom
import CombinedEnd

set_option autoImplicit false

namespace Lvm6.BipBridge

open RecursionFast Lvm Lvm.T Lvm.FS Lvm.Bip Lvm.X Lvm6 Lvm6.X LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Cert (scheme4 scheme0L schemeBU isBH isB isBH_of_isLeafH)
open Lvm6.Leaf (isLeaf isLeafH progLeaf schemeLeaf ExtLeaf RGLeaf specLeafG)
open Lvm6.Params17BS (mchgDrawC mchgDrawKq)
open Lvm6.Focus (queryT)
open Lvm6.Whir (drawDig)
open scoped NNReal ENNReal
/-! ## 4. Three-shape union mode dispatch (`mode4`) and congruences (`VBip4_off/leaf/on`, `ExBip4_off/leaf/on`) -/

/-- Merkle mode of the three-shape union scheme: `mchg` on version-3 Shape B, `tag228` on `P17` and `Pure-Leaf_16`. -/
def segLensOp (cO : ℕ → ℕ → ℕ) : List ℕ → ℕ → List Op → List ℕ
  | _, _, [] => []
  | ws, b, .rd :: os => segLensOp cO ws.tail (b + ws.getD 0 8) os
  | ws, b, .smp :: os => (32 + b) :: segLensOp cO ws 0 os
  | ws, b, .cap ht w :: os => segLensOp cO ws (b + 32 * 2 ^ cO ht w) os
  | ws, b, .opn _ :: os => segLensOp cO ws b os

def mode4 (x : List UInt8) : BipMode := if isBH x then .mchg else .tag228
/-! ## 5. Static FS-vs-Merkle disjointness (`noMerkleFS_scheme4`) and `commitsTagOK0_scheme4` -/

theorem step_follow_seg (S' : Scheme) (W : CapI → LeanVM.Protocol.Compile.Word)
    {a b : PS × Bytes} (hstep : S'.Step W a b) :
    ∀ (os₁ : List Op) (ws₁ : List ℕ) (buf₁ : ℕ),
      Follows a.1.p os₁ →
      (∀ k, S'.rw (nReads a.1.h + k) = ws₁.getD k 8) →
      ∃ os₂ ws₂ buf₂,
        Follows b.1.p os₂ ∧
        (∀ k, S'.rw (nReads b.1.h + k) = ws₂.getD k 8) ∧
        buf₂ + b.2.length = buf₁ + a.2.length ∧
        segLensOp S'.capOf ws₂ buf₂ os₂ = segLensOp S'.capOf ws₁ buf₁ os₁ := by
  cases hstep with
  | @read k h hb caps msg hlen =>
    intro os₁ ws₁ buf₁ hF hrw
    obtain ⟨h1, h2⟩ := hF
    cases os₁ with
    | nil => simp at h1
    | cons o os =>
      have ho : o = .rd := by simpa using h1
      subst ho
      have hw0 : S'.rw (nReads h) = ws₁.getD 0 8 := by simpa using hrw 0
      refine ⟨os, ws₁.tail, buf₁ + ws₁.getD 0 8, h2 _, ?_, ?_, rfl⟩
      · intro j
        rw [Lvm.FS.nReads_read, Len.getD_tail, ← hrw (j + 1), Nat.add_assoc, Nat.add_comm 1 j]
      · simp only [List.length_drop]; omega
  | @commit ht w k h hb caps msg hlen =>
    intro os₁ ws₁ buf₁ hF hrw
    obtain ⟨h1, h2⟩ := hF
    cases os₁ with
    | nil => simp at h1
    | cons o os =>
      have ho : o = .cap ht w := by simpa using h1
      subst ho
      have hcb : S'.capBytes ht w = 32 * 2 ^ S'.capOf ht w := rfl
      refine ⟨os, ws₁, buf₁ + 32 * 2 ^ S'.capOf ht w, h2, ?_, ?_, rfl⟩
      · intro j; rw [Lvm.FS.nReads_commit]; exact hrw j
      · simp only [List.length_drop]; omega
  | @«open» i ps k h hb caps msg rows _ =>
    intro os₁ ws₁ buf₁ hF hrw
    obtain ⟨h1, h2⟩ := hF
    cases os₁ with
    | nil => simp at h1
    | cons o os =>
      have ho : o = .opn i := by simpa using h1
      subst ho
      refine ⟨os, ws₁, buf₁, h2 rows, ?_, rfl, rfl⟩
      intro j; rw [Lvm.FS.nReads_query]; exact hrw j

theorem steps_follow_seg (S' : Scheme) (W : CapI → LeanVM.Protocol.Compile.Word)
    {a b : PS × Bytes} (hsteps : S'.Steps W a b) :
    ∀ (os₁ : List Op) (ws₁ : List ℕ) (buf₁ : ℕ),
      Follows a.1.p os₁ →
      (∀ k, S'.rw (nReads a.1.h + k) = ws₁.getD k 8) →
      ∃ os₂ ws₂ buf₂,
        Follows b.1.p os₂ ∧
        (∀ k, S'.rw (nReads b.1.h + k) = ws₂.getD k 8) ∧
        buf₂ + b.2.length = buf₁ + a.2.length ∧
        segLensOp S'.capOf ws₂ buf₂ os₂ = segLensOp S'.capOf ws₁ buf₁ os₁ := by
  induction hsteps with
  | refl =>
    intro os₁ ws₁ buf₁ hF hrw
    exact ⟨os₁, ws₁, buf₁, hF, hrw, rfl, rfl⟩
  | tail _ hstep ih =>
    intro os₁ ws₁ buf₁ hF hrw
    obtain ⟨osm, wsm, bufm, hFm, hrwm, hlm, hsm⟩ := ih os₁ ws₁ buf₁ hF hrw
    obtain ⟨os₂, ws₂, buf₂, hF₂, hrw₂, hl₂, hs₂⟩ := step_follow_seg S' W hstep osm wsm bufm hFm hrwm
    exact ⟨os₂, ws₂, buf₂, hF₂, hrw₂, hl₂.trans hlm, hs₂.trans hsm⟩

theorem isNodeP17_follow_seg (S : Scheme) (modeX : S.Stmt → BipMode)
    (hInit : ∀ x, ValidStmt S x → ∃ os ws,
      Follows (S.P x) os ∧
      (∀ k, (S.atS x).rw k = ws.getD k 8) ∧
      (segLensOp (S.atS x).capOf ws 0 os).all (fun n => decide (qTagLen n = 3)) = true)
    {L : Log} {j : ℕ} {I : S.NI} (hN : IsNodeP17 S modeX L j I) :
    ∃ os ws,
      Follows I.st.p os ∧
      (∀ k, (S.atS I.x).rw (nReads I.st.h + k) = ws.getD k 8) ∧
      (segLensOp (S.atS I.x).capOf ws 0 os).all (fun n => decide (qTagLen n = 3)) = true := by
  induction hN with
  | seed x hv _ _ _ _ _ =>
    obtain ⟨os, ws, hF, hrw, hall⟩ := hInit x hv
    exact ⟨os, ws, hF, fun k => by rw [show (S.seedNI x).st.h = [] from rfl, Lvm.FS.nReads_nil, Nat.zero_add]; exact hrw k, hall⟩
  | @child i j I qi ai a msg k hs hb caps hI hij hi hq hcap hst ih =>
    obtain ⟨os₁, ws₁, hF₁, hrw₁, hall₁⟩ := ih
    obtain ⟨os₂, ws₂, buf₂, hF₂, hrw₂, -, hseg⟩ :=
      steps_follow_seg (S.atS I.x) (wordOfP17 S L) hst os₁ ws₁ 0 hF₁ hrw₁
    obtain ⟨h1, h2⟩ := hF₂
    cases os₂ with
    | nil => simp at h1
    | cons o os₃ =>
      have ho : o = .smp := by simpa using h1
      subst ho
      rw [← hseg] at hall₁
      simp only [segLensOp, List.all_cons, Bool.and_eq_true] at hall₁
      refine ⟨os₃, ws₂, h2 (S.chal a), ?_, hall₁.2⟩
      intro m
      show (S.atS I.x).rw (nReads (hs ++ [.sample (S.chal a)]) + m) = ws₂.getD m 8
      rw [Lvm.FS.nReads_sample]; exact hrw₂ m

theorem mchgMoveStep_follow_seg (S : Scheme) (Lc : Log) (j : ℕ) (x : S.Stmt)
    {a b : VerifierProgram Bool × List Ev × List CapI × List ℕ × Bytes}
    (hstep : MchgMoveStep S Lc j x a b) :
    ∀ (os₁ : List Op) (ws₁ : List ℕ) (buf₁ : ℕ),
      Follows a.1 os₁ →
      (∀ k, (S.atS x).rw (nReads a.2.1 + k) = ws₁.getD k 8) →
      ∃ os₂ ws₂ buf₂,
        Follows b.1 os₂ ∧
        (∀ k, (S.atS x).rw (nReads b.2.1 + k) = ws₂.getD k 8) ∧
        buf₂ + b.2.2.2.2.length = buf₁ + a.2.2.2.2.length ∧
        segLensOp (S.atS x).capOf ws₂ buf₂ os₂ = segLensOp (S.atS x).capOf ws₁ buf₁ os₁ := by
  cases hstep with
  | @read k h caps jcs msg hlen =>
    intro os₁ ws₁ buf₁ hF hrw
    obtain ⟨h1, h2⟩ := hF
    cases os₁ with
    | nil => simp at h1
    | cons o os =>
      have ho : o = .rd := by simpa using h1
      subst ho
      have hw0 : (S.atS x).rw (nReads h) = ws₁.getD 0 8 := by simpa using hrw 0
      refine ⟨os, ws₁.tail, buf₁ + ws₁.getD 0 8, h2 _, ?_, ?_, rfl⟩
      · intro m
        rw [Lvm.FS.nReads_read, Len.getD_tail, ← hrw (m + 1), Nat.add_assoc, Nat.add_comm 1 m]
      · simp only [List.length_drop]; omega
  | @commit ht w k h caps jcs msg hlen =>
    intro os₁ ws₁ buf₁ hF hrw
    obtain ⟨h1, h2⟩ := hF
    cases os₁ with
    | nil => simp at h1
    | cons o os =>
      have ho : o = .cap ht w := by simpa using h1
      subst ho
      have hcb : S.capBytes ht w = 32 * 2 ^ (S.atS x).capOf ht w := rfl
      refine ⟨os, ws₁, buf₁ + 32 * 2 ^ (S.atS x).capOf ht w, h2, ?_, ?_, rfl⟩
      · intro m; rw [Lvm.FS.nReads_commit]; exact hrw m
      · simp only [List.length_drop]; omega

theorem mchgMoveSteps_follow_seg (S : Scheme) (Lc : Log) (j : ℕ) (x : S.Stmt)
    {a b : VerifierProgram Bool × List Ev × List CapI × List ℕ × Bytes}
    (hsteps : MchgMoveSteps S Lc j x a b) :
    ∀ (os₁ : List Op) (ws₁ : List ℕ) (buf₁ : ℕ),
      Follows a.1 os₁ →
      (∀ k, (S.atS x).rw (nReads a.2.1 + k) = ws₁.getD k 8) →
      ∃ os₂ ws₂ buf₂,
        Follows b.1 os₂ ∧
        (∀ k, (S.atS x).rw (nReads b.2.1 + k) = ws₂.getD k 8) ∧
        buf₂ + b.2.2.2.2.length = buf₁ + a.2.2.2.2.length ∧
        segLensOp (S.atS x).capOf ws₂ buf₂ os₂ = segLensOp (S.atS x).capOf ws₁ buf₁ os₁ := by
  induction hsteps with
  | refl =>
    intro os₁ ws₁ buf₁ hF hrw
    exact ⟨os₁, ws₁, buf₁, hF, hrw, rfl, rfl⟩
  | tail _ hstep ih =>
    intro os₁ ws₁ buf₁ hF hrw
    obtain ⟨osm, wsm, bufm, hFm, hrwm, hlm, hsm⟩ := ih os₁ ws₁ buf₁ hF hrw
    obtain ⟨os₂, ws₂, buf₂, hF₂, hrw₂, hl₂, hs₂⟩ := mchgMoveStep_follow_seg S Lc j x hstep osm wsm bufm hFm hrwm
    exact ⟨os₂, ws₂, buf₂, hF₂, hrw₂, hl₂.trans hlm, hs₂.trans hsm⟩

theorem mchgBridge_follow_seg (S : Scheme) (Lc : Log) (j : ℕ) {I : MchgNI S} {msg : Bytes}
    {k' : E → VerifierProgram Bool} {h' : List Ev} {caps' : List CapI} {jcs' : List ℕ}
    (hb : MchgBridge S Lc j I msg k' h' caps' jcs')
    {os₁ : List Op} {ws₁ : List ℕ}
    (hF₁ : Follows I.p os₁) (hrw₁ : ∀ m, (S.atS I.x).rw (nReads I.h + m) = ws₁.getD m 8) :
    ∃ os₃ ws₂,
      (∀ a, Follows (k' (S.chal a)) os₃) ∧
      (∀ a m, (S.atS I.x).rw (nReads (h' ++ [.sample (S.chal a)]) + m) = ws₂.getD m 8) ∧
      segLensOp (S.atS I.x).capOf ws₁ 0 os₁ = (32 + msg.length) :: segLensOp (S.atS I.x).capOf ws₂ 0 os₃ := by
  unfold MchgBridge at hb
  by_cases hm : msg = []
  · rw [ite_eq_left hm] at hb
    obtain ⟨hp, rfl, -, -⟩ := hb
    rw [hp] at hF₁
    obtain ⟨h1, h2⟩ := hF₁
    cases os₁ with
    | nil => simp at h1
    | cons o os₃ =>
      have ho : o = .smp := by simpa using h1
      subst ho
      refine ⟨os₃, ws₁, fun a => h2 (S.chal a), fun a m => by rw [Lvm.FS.nReads_sample]; exact hrw₁ m, ?_⟩
      simp [hm, segLensOp]
  · rw [ite_eq_right hm] at hb
    cases hp : I.p with
    | query i_q ps k_q =>
      rw [hp] at hb hF₁
      obtain ⟨hex, hst⟩ := hb
      obtain ⟨h1, h2⟩ := hF₁
      cases os₁ with
      | nil => simp at h1
      | cons o os₁' =>
        have ho : o = .opn i_q := by simpa using h1
        subst ho
        obtain ⟨os₂, ws₂, buf₂, hF₂, hrw₂, hlen, hseg⟩ := mchgMoveSteps_follow_seg S Lc j I.x hst
          os₁' ws₁ 0 (h2 (Classical.choose hex)) (fun m => by rw [Lvm.FS.nReads_query]; exact hrw₁ m)
        simp only [List.length_nil, Nat.add_zero, Nat.zero_add] at hlen
        obtain ⟨h1', h2'⟩ := hF₂
        cases os₂ with
        | nil => simp at h1'
        | cons o' os₃ =>
          have ho' : o' = .smp := by simpa using h1'
          subst ho'
          refine ⟨os₃, ws₂, fun a => h2' (S.chal a),
            fun a m => by rw [Lvm.FS.nReads_sample]; exact hrw₂ m, ?_⟩
          simp only [segLensOp, ← hseg, hlen]
    | ret _ | fail | grind _ _ | read _ | sample _ | commit _ _ _ =>
      rw [hp] at hb hF₁
      obtain ⟨os₂, ws₂, buf₂, hF₂, hrw₂, hlen, hseg⟩ :=
        mchgMoveSteps_follow_seg S Lc j I.x hb os₁ ws₁ 0 hF₁ hrw₁
      simp only [List.length_nil, Nat.add_zero, Nat.zero_add] at hlen
      obtain ⟨h1', h2'⟩ := hF₂
      cases os₂ with
      | nil => simp at h1'
      | cons o' os₃ =>
        have ho' : o' = .smp := by simpa using h1'
        subst ho'
        refine ⟨os₃, ws₂, fun a => h2' (S.chal a),
          fun a m => by rw [Lvm.FS.nReads_sample]; exact hrw₂ m, ?_⟩
        rw [← hseg, segLensOp, hlen]

theorem isNodeMchg_follow_seg (S : Scheme) (modeX : S.Stmt → BipMode)
    (hInit : ∀ x, ValidStmt S x → ∃ os ws,
      Follows (S.P x) os ∧
      (∀ k, (S.atS x).rw k = ws.getD k 8) ∧
      (segLensOp (S.atS x).capOf ws 0 os).all (fun n => decide (qTagLen n = 3)) = true)
    {L : Log} {j : ℕ} {I : MchgNI S} (hN : IsNodeMchg S modeX L j I) :
    ∃ os ws,
      Follows I.p os ∧
      (∀ k, (S.atS I.x).rw (nReads I.h + k) = ws.getD k 8) ∧
      (segLensOp (S.atS I.x).capOf ws 0 os).all (fun n => decide (qTagLen n = 3)) = true := by
  induction hN with
  | seed x hv _ _ _ _ _ =>
    obtain ⟨os, ws, hF, hrw, hall⟩ := hInit x hv
    exact ⟨os, ws, hF, fun k => by rw [show (seedMchgNI S x).h = [] from rfl, Lvm.FS.nReads_nil, Nat.zero_add]; exact hrw k, hall⟩
  | @child i j I qi ai a msg k' h' caps' jcs' hI hij hi hq hcap hb ih =>
    obtain ⟨os₁, ws₁, hF₁, hrw₁, hall₁⟩ := ih
    obtain ⟨os₃, ws₂, hF₃, hrw₂, hseg⟩ := mchgBridge_follow_seg S (L.take j) j hb hF₁ hrw₁
    rw [hseg, List.all_cons, Bool.and_eq_true] at hall₁
    refine ⟨os₃, ws₂, ?_, ?_, hall₁.2⟩
    · unfold childMchgNI; split_ifs <;> exact hF₃ a
    · intro m; unfold childMchgNI; split_ifs <;> exact hrw₂ a m

theorem hdr6_length {π : Proof} {x body : List UInt8} (e : V.hdr6 (toV P17) π = some (x, body)) :
    x.length = 824 := by
  unfold V.hdr6 at e
  split at e
  · rename_i hs
    have h1 := (Prod.mk.inj (Option.some.inj e)).1
    rw [← h1, List.length_take]
    change min 824 π.data.size = 824
    have hsz : π.size = π.data.size := rfl
    have hlen : V.hdrLen (toV P17) = 824 := rfl
    omega
  · cases e

theorem segLens_P17_ok :
    (segLensOp (V.capOfL Cert.levs4) (V.widths (sched6 P17)) 0 (opsOf P17.levs (sched6 P17))).all
      (fun n => decide (qTagLen n = 3)) = true := by
  unfold Cert.levs4
  rw [opsOf_P17, sched6_P17_eq]
  decide +kernel

theorem segLens_P17L_ok :
    (segLensOp (V.capOfL Cert.levs4) (V.widths (sched6L P17L)) 0 (opsOf P17L.levs (sched6L P17L))).all
      (fun n => decide (qTagLen n = 3)) = true := by
  unfold Cert.levs4
  decide +kernel

theorem segLens_P17B_ok :
    (segLensOp (V.capOfL Cert.levs4) (V.widths (sched6B P17B)) 0 (opsOf (levsB P17B) (sched6B P17B))).all
      (fun n => decide (qTagLen n = 3)) = true := by
  unfold Cert.levs4
  decide +kernel

/-- **Exact FS-vs-Merkle query-length disjointness** for `scheme4` under `mode4` (P17, Pure-Leaf_16, and MCHG). -/
theorem noMerkleFS_scheme4 (Φ : Phases) (hF17 : PhasesFollow Φ P17) (vk : Digest)
    (P₂ : List UInt8 → VerifierProgram Bool) (ok₂ : Digest → List UInt8 → Bool)
    (hF2 : ∀ x, Follows (P₂ x) (opsOf (levsB P17B) (sched6B P17B))) :
    NoMerkleFS (scheme4 Φ vk P₂ ok₂) mode4 := by
  set S := scheme4 Φ vk P₂ ok₂
  have hInit : ∀ x, ValidStmt S x → ∃ os ws,
      Follows (S.P x) os ∧
      (∀ k, (S.atS x).rw k = ws.getD k 8) ∧
      (segLensOp (S.atS x).capOf ws 0 os).all (fun n => decide (qTagLen n = 3)) = true := by
    intro x _
    by_cases hxb : isBH x = true
    · refine ⟨opsOf (levsB P17B) (sched6B P17B), V.widths (sched6B P17B), ?_, ?_, segLens_P17B_ok⟩
      · show Follows (if isBH x = true then P₂ x else _) _
        rw [ite_eq_left hxb]; exact hF2 x
      · intro k
        have hr : (S.atS x).rw k = ((schemeBU Φ vk P₂ ok₂).atS x).rw k :=
          congrFun (Cert.agree4B Φ vk P₂ ok₂ x hxb).rw k
        rw [hr]
        show max 1 (V.rwOf (sched6B P17B) k) = (V.widths (sched6B P17B)).getD k 8
        rw [Nat.max_eq_right (V.rwOf_pos _ _), V.rwOf]
    · have hxf : isBH x = false := Bool.eq_false_iff.mpr hxb
      by_cases hxl : isLeafH x = true
      · refine ⟨opsOf P17L.levs (sched6L P17L), V.widths (sched6L P17L), ?_, ?_, segLens_P17L_ok⟩
        · show Follows (if isBH x = true then P₂ x else if isLeafH x = true then progLeaf x else _) _
          simp only [hxf, hxl, Bool.false_eq_true, ↓reduceIte]
          exact Lvm6.Leaf.progLeaf_follows x
        · intro k
          have hr : (S.atS x).rw k = ((schemeLeaf vk).atS x).rw k :=
            congrFun (Cert.agree4L Φ vk P₂ ok₂ x hxl).rw k
          rw [hr]; rfl
      · have hxlf : isLeafH x = false := Bool.eq_false_iff.mpr hxl
        refine ⟨opsOf P17.levs (sched6 P17), V.widths (sched6 P17), ?_, ?_, segLens_P17_ok⟩
        · show Follows (if isBH x = true then P₂ x else if isLeafH x = true then progLeaf x else
              (schemeOf (prog6 Φ) P17 vk).P x) _
          simp only [hxf, hxlf, Bool.false_eq_true, ↓reduceIte]
          exact prog6_sched Φ hF17 vk x
        · intro k
          have hr : (S.atS x).rw k = ((schemeOf (prog6 Φ) P17 vk).atS x).rw k :=
            congrFun (Cert.agree4A Φ vk P₂ ok₂ x hxf hxlf).rw k
          rw [hr]; rfl
  intro L q hqtag
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨x, ⟨⟨π, body, hhdr⟩, -, r, a₀, -, rfl, -⟩⟩
    have hxlen : x.length = 824 := hdr6_length hhdr
    have hsz : (S.seedQ a₀ x).size = 856 := by rw [Scheme.seedQ_size]; show 32 + x.length = 856; omega
    exact hqtag (by unfold qTag; rw [hsz]; decide)
  · rintro ⟨i, I₀, msg, k, hs, hb, caps, ⟨hI, ⟨qi, ai, -, rfl⟩, -, hst⟩⟩
    obtain ⟨os₁, ws₁, hF₁, hrw₁, hall₁⟩ := isNodeP17_follow_seg S mode4 hInit hI
    obtain ⟨os₂, ws₂, buf₂, hF₂, -, hlen, hseg⟩ :=
      steps_follow_seg (S.atS I₀.x) (wordOfP17 S L) hst os₁ ws₁ 0 hF₁ hrw₁
    simp only [List.length_nil, Nat.add_zero, Nat.zero_add] at hlen
    obtain ⟨h1, -⟩ := hF₂
    cases os₂ with
    | nil => simp at h1
    | cons o os₃ =>
      have ho : o = .smp := by simpa using h1
      subst ho
      rw [← hseg] at hall₁
      simp only [segLensOp, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall₁
      have hsz : (toQ (ai.toList ++ msg)).size = 32 + msg.length := by simp [size_toQ]
      exact hqtag (by unfold qTag; rw [hsz, ← hlen]; exact hall₁.1)
  · rintro ⟨x, ⟨⟨π, body, hhdr⟩, -, r, a₀, -, rfl, -⟩⟩
    have hxlen : x.length = 824 := hdr6_length hhdr
    have hsz : (S.seedQ a₀ x).size = 856 := by rw [Scheme.seedQ_size]; show 32 + x.length = 856; omega
    exact hqtag (by unfold qTag; rw [hsz]; decide)
  · rintro ⟨i, I₀, msg, k', h', caps', jcs', ⟨hI, ⟨qi, ai, -, rfl⟩, -, hb⟩⟩
    obtain ⟨os₁, ws₁, hF₁, hrw₁, hall₁⟩ := isNodeMchg_follow_seg S mode4 hInit hI
    obtain ⟨_, _, _, _, hseg⟩ := mchgBridge_follow_seg S L L.length hb hF₁ hrw₁
    rw [hseg, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall₁
    have hsz : (toQ (ai.toList ++ msg)).size = 32 + msg.length := by simp [size_toQ]
    exact hqtag (by unfold qTag; rw [hsz]; exact hall₁.1)

theorem commitsTagOK0_of_follows (S : Scheme) :
    ∀ (p : VerifierProgram Bool) (os : List Op), Follows p os →
      (∀ ht w, Op.cap ht w ∈ os → qTagLen (8 * min (S.occ ht w) w) = 0) →
      CommitsTagOK0 S p
  | .ret _, _, _, _ => trivial
  | .fail, _, _, _ => trivial
  | .grind _ _, _, h, _ => False.elim h
  | .read k, os, h, hK => fun x => by
    cases os with
    | nil => cases h.1
    | cons o os =>
      exact commitsTagOK0_of_follows S (k x) os (h.2 x) fun ht w hm =>
        hK ht w (List.mem_cons_of_mem _ hm)
  | .sample k, os, h, hK => fun c => by
    cases os with
    | nil => cases h.1
    | cons o os =>
      exact commitsTagOK0_of_follows S (k c) os (h.2 c) fun ht w hm =>
        hK ht w (List.mem_cons_of_mem _ hm)
  | .commit ht w k, os, h, hK => by
    cases os with
    | nil => cases h.1
    | cons o os =>
      have ho : o = Op.cap ht w := Option.some.inj h.1
      subst ho
      exact ⟨hK ht w List.mem_cons_self,
        commitsTagOK0_of_follows S k os h.2 fun a b hm => hK a b (List.mem_cons_of_mem _ hm)⟩
  | .query i ps k, os, h, hK => fun r => by
    cases os with
    | nil => cases h.1
    | cons o os =>
      exact commitsTagOK0_of_follows S (k r) os (h.2 r) fun ht w hm =>
        hK ht w (List.mem_cons_of_mem _ hm)

theorem leafTags_P17_ok :
    (opsOf P17.levs (sched6 P17)).all (fun o =>
      match o with
      | .cap ht w => decide (qTagLen (8 * min (V.occL Cert.levs4 ht w) w) = 0)
      | _ => true) = true := by
  unfold Cert.levs4
  rw [opsOf_P17]
  decide +kernel

theorem leafTags_P17L_ok :
    (opsOf P17L.levs (sched6L P17L)).all (fun o =>
      match o with
      | .cap ht w => decide (qTagLen (8 * min (V.occL Cert.levs4 ht w) w) = 0)
      | _ => true) = true := by
  unfold Cert.levs4
  decide +kernel

/-- **Exact P17 / Pure-Leaf_16 leaf-tag compliance** (`CommitsTagOK0`) for `scheme4` on `mode4 x = .tag228`. -/
theorem commitsTagOK0_scheme4 (Φ : Phases) (hF17 : PhasesFollow Φ P17) (vk : Digest)
    (P₂ : List UInt8 → VerifierProgram Bool) (ok₂ : Digest → List UInt8 → Bool) :
    ∀ x, ValidStmt (scheme4 Φ vk P₂ ok₂) x → mode4 x = .tag228 →
      CommitsTagOK0 (scheme4 Φ vk P₂ ok₂) ((scheme4 Φ vk P₂ ok₂).P x) := by
  intro x _ hmx
  have hxb : isBH x = false := by
    unfold mode4 at hmx
    cases hb : isBH x
    · rfl
    · simp [hb] at hmx
  by_cases hxl : isLeafH x = true
  · have hP : (scheme4 Φ vk P₂ ok₂).P x = progLeaf x := by
      show (if isBH x = true then P₂ x else if isLeafH x = true then progLeaf x else _) = _
      simp only [hxb, hxl, Bool.false_eq_true, ↓reduceIte]
    rw [hP]
    exact commitsTagOK0_of_follows (scheme4 Φ vk P₂ ok₂) (progLeaf x)
      (opsOf P17L.levs (sched6L P17L)) (Lvm6.Leaf.progLeaf_follows x) fun ht w hmem =>
        of_decide_eq_true (List.all_eq_true.mp leafTags_P17L_ok (.cap ht w) hmem)
  · have hxlf : isLeafH x = false := Bool.eq_false_iff.mpr hxl
    have hP : (scheme4 Φ vk P₂ ok₂).P x = (schemeOf (prog6 Φ) P17 vk).P x := by
      show (if isBH x = true then P₂ x else if isLeafH x = true then progLeaf x else _) = _
      simp only [hxb, hxlf, Bool.false_eq_true, ↓reduceIte]
    rw [hP]
    exact commitsTagOK0_of_follows (scheme4 Φ vk P₂ ok₂) ((schemeOf (prog6 Φ) P17 vk).P x)
      (opsOf P17.levs (sched6 P17)) (prog6_sched Φ hF17 vk x) fun ht w hmem =>
        of_decide_eq_true (List.all_eq_true.mp leafTags_P17_ok (.cap ht w) hmem)

/-! ## 6. Structural `MchgProgOK` proof for `Subfield32.Snd.P₂` -/

section MchgProgOKProof

private def noCapOpnB (os : List Op) : Bool :=
  os.all fun | .cap _ _ => false | .opn _ => false | _ => true

private structure NoCapOpn {α : Type} (p : VerifierProgram α) : Prop where
  noCommit : ∀ l ht w k, p.after l ≠ some (.commit ht w k)
  noQuery : ∀ l i ps k, p.after l ≠ some (.query i ps k)
  retNC : ∀ l a, p.after l = some (.ret a) → commits l = []

private theorem noCapOpn_of_follows {α : Type} :
    ∀ {p : VerifierProgram α} {os : List Op}, Follows p os → noCapOpnB os = true → NoCapOpn p := by
  intro p os hF hno
  have hmain : ∀ l q, p.after l = some q →
      commits l = [] ∧ (∀ ht w k, q ≠ .commit ht w k) ∧ (∀ i ps k, q ≠ .query i ps k) := by
    intro l
    induction l generalizing p os with
    | nil =>
      intro q hq
      simp only [VerifierProgram.after, Option.some.injEq] at hq; subst hq
      refine ⟨rfl, fun ht w k hEq => ?_, fun i ps k hEq => ?_⟩
      · subst hEq; cases os with
        | nil => simp [Follows] at hF
        | cons o os =>
          have : o = .cap ht w := by simpa [Follows] using hF.1
          subst this; simp [noCapOpnB] at hno
      · subst hEq; cases os with
        | nil => simp [Follows] at hF
        | cons o os =>
          have : o = .opn i := by simpa [Follows] using hF.1
          subst this; simp [noCapOpnB] at hno
    | cons e l ih =>
      intro q hq
      cases p with
      | ret _ | fail => simp [VerifierProgram.after] at hq
      | grind _ _ => exact hF.elim
      | read k =>
        cases e <;> simp [VerifierProgram.after] at hq
        cases os with
        | nil => simp [Follows] at hF
        | cons o os =>
          have hno' : noCapOpnB os = true := by
            unfold noCapOpnB at hno ⊢
            simp only [List.all_cons, Bool.and_eq_true] at hno
            exact hno.2
          obtain ⟨hc, h1, h2⟩ := ih (hF.2 _) hno' q hq
          exact ⟨by simpa [commits] using hc, h1, h2⟩
      | sample k =>
        cases e <;> simp [VerifierProgram.after] at hq
        cases os with
        | nil => simp [Follows] at hF
        | cons o os =>
          have hno' : noCapOpnB os = true := by
            unfold noCapOpnB at hno ⊢
            simp only [List.all_cons, Bool.and_eq_true] at hno
            exact hno.2
          obtain ⟨hc, h1, h2⟩ := ih (hF.2 _) hno' q hq
          exact ⟨by simpa [commits] using hc, h1, h2⟩
      | commit ht w k =>
        cases os with
        | nil => simp [Follows] at hF
        | cons o os =>
          have : o = .cap ht w := by simpa [Follows] using hF.1
          subst this; simp [noCapOpnB] at hno
      | query i ps k =>
        cases os with
        | nil => simp [Follows] at hF
        | cons o os =>
          have : o = .opn i := by simpa [Follows] using hF.1
          subst this; simp [noCapOpnB] at hno
  exact ⟨fun l ht w k h => (hmain l _ h).2.1 ht w k rfl,
    fun l i ps k h => (hmain l _ h).2.2 i ps k rfl,
    fun l a h => (hmain l _ h).1⟩

private theorem noCapOpn_bind {α β : Type} {p : VerifierProgram α} {f : α → VerifierProgram β}
    (hp : NoCapOpn p) (hf : ∀ a, NoCapOpn (f a)) : NoCapOpn (p >>= f) := by
  refine ⟨fun l ht w k h => ?_, fun l i ps k h => ?_, fun l b h => ?_⟩
  · rcases VerifierProgram.after_bind_cases f h with ⟨q, hq, heq⟩ | ⟨a, l₁, l₂, _, _, _, hf2⟩
    · cases q with
      | ret a => exact (hf a).noCommit [] ht w k (by simpa [VerifierProgram.after] using heq.symm)
      | commit ht' w' k' => exact hp.noCommit l ht' w' k' hq
      | fail | grind _ _ | read _ | sample _ | query _ _ _ => simp [VerifierProgram.bind] at heq
    · exact (hf a).noCommit l₂ ht w k hf2
  · rcases VerifierProgram.after_bind_cases f h with ⟨q, hq, heq⟩ | ⟨a, l₁, l₂, _, _, _, hf2⟩
    · cases q with
      | ret a => exact (hf a).noQuery [] i ps k (by simpa [VerifierProgram.after] using heq.symm)
      | query i' ps' k' => exact hp.noQuery l i' ps' k' hq
      | fail | grind _ _ | read _ | sample _ | commit _ _ _ => simp [VerifierProgram.bind] at heq
    · exact (hf a).noQuery l₂ i ps k hf2
  · rcases VerifierProgram.after_bind_cases f h with ⟨q, hq, heq⟩ | ⟨a, l₁, l₂, rfl, h1, _, h2⟩
    · cases q with
      | ret a => exact hp.retNC l a hq
      | fail | grind _ _ | read _ | sample _ | commit _ _ _ | query _ _ _ => simp [VerifierProgram.bind] at heq
    · rw [VerifierProgram.commits_app, hp.retNC l₁ a h1, (hf a).retNC l₂ b h2]; rfl

private theorem noCapOpn_ret {α : Type} (a : α) : NoCapOpn (VerifierProgram.ret a) :=
  ⟨fun l _ _ _ h => by cases l <;> simp [VerifierProgram.after] at h,
   fun l _ _ _ h => by cases l <;> simp [VerifierProgram.after] at h,
   fun l _ h => by cases l <;> simp [VerifierProgram.after, commits] at h ⊢⟩

private theorem noCapOpn_fail {α : Type} : NoCapOpn (VerifierProgram.fail : VerifierProgram α) :=
  ⟨fun l _ _ _ h => by cases l <;> simp [VerifierProgram.after] at h,
   fun l _ _ _ h => by cases l <;> simp [VerifierProgram.after] at h,
   fun l _ h => by cases l <;> simp [VerifierProgram.after] at h⟩

private theorem noCapOpn_require (c : Prop) [Decidable c] : NoCapOpn (VerifierProgram.require c) := by
  unfold VerifierProgram.require; split_ifs; exact noCapOpn_ret (); exact noCapOpn_fail

private theorem noCapOpn_sep : NoCapOpn (Lvm6.Whir.chalE2T.sep) :=
  noCapOpn_of_follows (show Follows Lvm6.Whir.chalE2.sep [Op.smp] from ⟨rfl, fun _ => rfl⟩) rfl

private theorem noCapOpn_readF : NoCapOpn (Lvm6.Whir.readF Lvm6.Whir.chalE2T.toChalIface) :=
  noCapOpn_of_follows Lvm6.Whir.follows_readF rfl

private theorem noCapOpn_readFs (n : ℕ) : NoCapOpn (Lvm6.Whir.readFs Lvm6.Whir.chalE2T.toChalIface n) :=
  noCapOpn_of_follows (Lvm6.Whir.follows_readFs n) (by induction n <;> simp [noCapOpnB, List.replicate_succ, *])

private theorem noCapOpn_grpT (T k : ℕ) : NoCapOpn (Lvm6.Whir.chalE2T.grpT T k) :=
  noCapOpn_of_follows (Lvm6.Subfield32.Deployed.follows_grpT T k)
    (by simp [noCapOpnB, List.all_replicate])

private theorem noCapOpn_roundsPT (T j : ℕ) : NoCapOpn (Lvm6.Whir.roundsPT Lvm6.Whir.chalE2T T j) :=
  noCapOpn_of_follows (Lvm6.Subfield32.Deployed.follows_roundsPT T j)
    (by induction j with | zero => rfl | succ n ih => simpa [List.replicate_succ, noCapOpnB, Lvm6.Whir.roundOps] using ih)

private theorem trailingSamples_append_nonSample (h₁ l₂ : List Ev)
    (hne : ∃ e ∈ l₂, ∀ c, e ≠ Ev.sample c) :
    trailingSamples (h₁ ++ l₂) = trailingSamples l₂ := by
  induction h₁ with
  | nil => rfl
  | cons e rest ih =>
    cases e with
    | sample c =>
      simp only [List.cons_append, trailingSamples]
      rw [if_neg]
      · exact ih
      · rw [List.all_eq_true]; push_neg
        obtain ⟨x, hx, hnc⟩ := hne
        refine ⟨x, List.mem_append_right rest hx, ?_⟩
        cases x with
        | sample c' => exact absurd rfl (hnc c')
        | read _ | grind _ | commit _ _ _ | query _ => simp
    | read _ | grind _ | commit _ _ _ | query _ => simp only [List.cons_append, trailingSamples, ih]

private theorem drawN_after_ret {α : Type} :
    ∀ (k : ℕ) (f : List E → VerifierProgram α) (l : List Ev) (a : α),
      (∀ cs, ∃ b, f cs = .ret b) →
      (drawN k f).after l = some (.ret a) →
      ∃ cs : List E, cs.length = k ∧ l = cs.map Ev.sample ∧ f cs = .ret a := by
  intro k
  induction k with
  | zero =>
    intro f l a hf h
    obtain ⟨b, hb⟩ := hf []
    rw [drawN, hb] at h
    cases l with
    | nil => exact ⟨[], rfl, rfl, by rw [hb]; simpa [VerifierProgram.after] using h⟩
    | cons _ _ => simp [VerifierProgram.after] at h
  | succ k ih =>
    intro f l a hf h
    cases l with
    | nil => simp [drawN, VerifierProgram.after] at h
    | cons e l' =>
      cases e with
      | sample c =>
        simp only [drawN, VerifierProgram.after] at h
        obtain ⟨cs, hlen, rfl, hret⟩ := ih (fun cs => f (c :: cs)) l' a (fun cs => hf (c :: cs)) h
        exact ⟨c :: cs, by simp [hlen], rfl, hret⟩
      | read _ | grind _ | commit _ _ _ | query _ => simp [drawN, VerifierProgram.after] at h

private theorem grp6T_after_ret (T k : ℕ) {l : List Ev} {qv : List E2}
    (h : (Lvm6.Whir.chalE2T.grpT T k).after l = some (.ret qv)) :
    commits l = [] ∧
    ∃ (x : E) (c0 : E) (cs : List E),
      cs.length = k ∧ powOKT T c0 ∧ l = Ev.read x :: Ev.sample c0 :: cs.map Ev.sample ∧
      qv = e2OfE c0 :: cs.map e2OfE := by
  change (VerifierProgram.readScalar >>= fun _ => draws6P (powOKT T) k).after l = some (.ret qv) at h
  cases l with
  | nil => simp [Bind.bind, VerifierProgram.readScalar, VerifierProgram.bind, VerifierProgram.after] at h
  | cons e l1 =>
    cases e with
    | read x =>
      simp only [Bind.bind, VerifierProgram.readScalar, VerifierProgram.bind, VerifierProgram.after] at h
      cases l1 with
      | nil => simp [draws6P, VerifierProgram.after] at h
      | cons e2 l2 =>
        cases e2 with
        | sample c0 =>
          simp only [draws6P, VerifierProgram.after] at h
          by_cases hpow : powOKT T c0
          · rw [ite_eq_left hpow] at h
            obtain ⟨cs, hlen, rfl, hret⟩ := drawN_after_ret k (fun cs => .ret (e2OfE c0 :: cs.map e2OfE))
              l2 qv (fun cs => ⟨_, rfl⟩) h
            have hqeq : e2OfE c0 :: cs.map e2OfE = qv := VerifierProgram.ret.inj hret
            have hc : commits (Ev.read x :: Ev.sample c0 :: cs.map Ev.sample) = [] := by
              simp only [commits]
              clear * -
              induction cs with
              | nil => rfl
              | cons _ _ ih => exact ih
            exact ⟨hc, x, c0, cs, hlen, hpow, rfl, hqeq.symm⟩
          · rw [ite_eq_right hpow] at h
            cases l2 <;> simp [VerifierProgram.after] at h
        | read _ | grind _ | commit _ _ _ | query _ => simp [draws6P, VerifierProgram.after] at h
    | sample _ | grind _ | commit _ _ _ | query _ =>
      simp [Bind.bind, VerifierProgram.readScalar, VerifierProgram.bind, VerifierProgram.after] at h

/-- Compositional MCHG program structural invariant starting with `n0` existing commitments. -/
private structure MchgSubOK {α : Type} (p : VerifierProgram α) (n0 : ℕ) : Prop where
  hCommit : ∀ h_pre l ht w k, (commits h_pre).length = n0 → p.after l = some (.commit ht w k) →
    let i := (commits (h_pre ++ l)).length
    i < 3 ∧ ht = mchgTreeHt i ∧ V.capOfL Cert.levs4 ht w = 0 ∧
      8 * min (V.occL Cert.levs4 ht w) w = mchgLeafBytes i ∧
      ((∃ k', k = .sample k') ∨ (∃ k₁, k = .read k₁ ∧ ∀ v, ∃ k₂, k₁ v = .sample k₂))
  hQuery : ∀ h_pre l i ps k, (commits h_pre).length = n0 → p.after l = some (.query i ps k) →
    let cs := trailingSamples (h_pre ++ l)
    i < 3 ∧ i < (commits (h_pre ++ l)).length ∧
    ps.length ≤ (mchgDrawKq i + 1) * mchgDrawC i ∧
    mchgDrawKq i + 1 ≤ cs.length ∧
    powOKT (queryT.getD i 0) (cs.getD 0 0) ∧
    (∀ (r : ℕ) (hr : r < ps.length),
      ps[r] % 2 ^ mchgTreeHt i =
        (drawDig (mchgTreeHt i) (e2OfE (cs.getD (r / mchgDrawC i) 0)) (r % mchgDrawC i)).val)
  hAfterQ : ∀ l i ps k, p.after l = some (.query i ps k) →
    (∀ rows, (∃ k', k rows = .read k') ∨ (∃ b, k rows = .ret b) ∨ k rows = .fail) ∧
    (∀ rows (es : List E) ht w kc, (k rows).after (es.map Ev.read) ≠ some (.commit ht w kc)) ∧
    (∀ rows₁ rows₂ (es₁ es₂ : List E) k₁ k₂,
      (k rows₁).after (es₁.map Ev.read) = some (.sample k₁) →
      (k rows₂).after (es₂.map Ev.read) = some (.sample k₂) →
      es₁.length = es₂.length ∧ (es₁ = es₂ → k₁ = k₂))

private theorem mchgSubOK_bind_noCapOpn {α β : Type} {p : VerifierProgram α} {f : α → VerifierProgram β}
    {n0 : ℕ} (hp : NoCapOpn p) (hf : ∀ a, MchgSubOK (f a) n0) : MchgSubOK (p >>= f) n0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h_pre l ht w k hn0 ha
    rcases VerifierProgram.after_bind_cases f ha with ⟨q, hq, heq⟩ | ⟨a, l₁, l₂, rfl, h1, _, h2⟩
    · cases q with
      | ret a =>
        have hlen : (commits (h_pre ++ l)).length = n0 := by
          rw [VerifierProgram.commits_app, hp.retNC l a hq, List.append_nil]; exact hn0
        simpa using (hf a).hCommit (h_pre ++ l) [] ht w k hlen (by simpa [VerifierProgram.after] using heq.symm)
      | commit ht' w' k' => exact absurd hq (hp.noCommit l ht' w' k')
      | fail | grind _ _ | read _ | sample _ | query _ _ _ => simp [VerifierProgram.bind] at heq
    · have hlen : (commits (h_pre ++ l₁)).length = n0 := by
        rw [VerifierProgram.commits_app, hp.retNC l₁ a h1, List.append_nil]; exact hn0
      simpa [List.append_assoc] using (hf a).hCommit (h_pre ++ l₁) l₂ ht w k hlen h2
  · intro h_pre l i ps k hn0 ha
    rcases VerifierProgram.after_bind_cases f ha with ⟨q, hq, heq⟩ | ⟨a, l₁, l₂, rfl, h1, _, h2⟩
    · cases q with
      | ret a =>
        have hlen : (commits (h_pre ++ l)).length = n0 := by
          rw [VerifierProgram.commits_app, hp.retNC l a hq, List.append_nil]; exact hn0
        simpa using (hf a).hQuery (h_pre ++ l) [] i ps k hlen (by simpa [VerifierProgram.after] using heq.symm)
      | query i' ps' k' => exact absurd hq (hp.noQuery l i' ps' k')
      | fail | grind _ _ | read _ | sample _ | commit _ _ _ => simp [VerifierProgram.bind] at heq
    · have hlen : (commits (h_pre ++ l₁)).length = n0 := by
        rw [VerifierProgram.commits_app, hp.retNC l₁ a h1, List.append_nil]; exact hn0
      simpa [List.append_assoc] using (hf a).hQuery (h_pre ++ l₁) l₂ i ps k hlen h2
  · intro l i ps k ha
    rcases VerifierProgram.after_bind_cases f ha with ⟨q, hq, heq⟩ | ⟨a, _, l₂, _, _, _, h2⟩
    · cases q with
      | ret a => exact (hf a).hAfterQ [] i ps k (by simpa [VerifierProgram.after] using heq.symm)
      | query i' ps' k' => exact absurd hq (hp.noQuery l i' ps' k')
      | fail | grind _ _ | read _ | sample _ | commit _ _ _ => simp [VerifierProgram.bind] at heq
    · exact (hf a).hAfterQ l₂ i ps k h2

private theorem mchgSubOK_commit_sep {β : Type} (ht wd n0 : ℕ)
    (f : Unit → VerifierProgram β)
    (hsh : n0 < 3 ∧ ht = mchgTreeHt n0 ∧ V.capOfL Cert.levs4 ht wd = 0 ∧
      8 * min (V.occL Cert.levs4 ht wd) wd = mchgLeafBytes n0)
    (hf : ∀ u, MchgSubOK (f u) (n0 + 1)) :
    MchgSubOK (VerifierProgram.readCommitment ht wd >>= fun _ => Lvm6.Whir.chalE2T.sep >>= f) n0 := by
  have hProgEq : (VerifierProgram.readCommitment ht wd >>= fun _ => Lvm6.Whir.chalE2T.sep >>= f) =
      .commit ht wd (.sample fun _ => f ()) := by
    simp only [VerifierProgram.readCommitment, Lvm6.Whir.chalE2T, Lvm6.Whir.chalE2, Lvm.E2V.e2Sep,
      VerifierProgram.sampleChallenge, Bind.bind, Pure.pure, VerifierProgram.bind]
  rw [hProgEq]
  refine ⟨?_, ?_, ?_⟩
  · intro h_pre l ht' w' k hn0 ha
    cases l with
    | nil =>
      simp only [VerifierProgram.after, Option.some.injEq, VerifierProgram.commit.injEq] at ha
      obtain ⟨rfl, rfl, rfl⟩ := ha
      rw [List.append_nil, hn0]
      exact ⟨hsh.1, hsh.2.1, hsh.2.2.1, hsh.2.2.2, Or.inl ⟨fun _ => f (), rfl⟩⟩
    | cons e l' =>
      cases e with
      | commit ht'' w'' W'' =>
        simp only [VerifierProgram.after] at ha
        cases l' with
        | nil => simp [VerifierProgram.after] at ha
        | cons e2 l'' =>
          cases e2 with
          | sample c =>
            simp only [VerifierProgram.after] at ha
            split_ifs at ha with hhw
            have hlen : (commits (h_pre ++ [Ev.commit ht'' w'' W'', Ev.sample c])).length = n0 + 1 := by
              rw [VerifierProgram.commits_app]; simp [commits, hn0]
            simpa [List.append_assoc] using (hf ()).hCommit (h_pre ++ [Ev.commit ht'' w'' W'', Ev.sample c]) l'' ht' w' k hlen ha
          | read _ | grind _ | commit _ _ _ | query _ => simp [VerifierProgram.after] at ha
      | read _ | sample _ | grind _ | query _ => simp [VerifierProgram.after] at ha
  · intro h_pre l i ps k hn0 ha
    cases l with
    | nil => simp [VerifierProgram.after] at ha
    | cons e l' =>
      cases e with
      | commit ht'' w'' W'' =>
        simp only [VerifierProgram.after] at ha
        cases l' with
        | nil => simp [VerifierProgram.after] at ha
        | cons e2 l'' =>
          cases e2 with
          | sample c =>
            simp only [VerifierProgram.after] at ha
            split_ifs at ha with hhw
            have hlen : (commits (h_pre ++ [Ev.commit ht'' w'' W'', Ev.sample c])).length = n0 + 1 := by
              rw [VerifierProgram.commits_app]; simp [commits, hn0]
            simpa [List.append_assoc] using (hf ()).hQuery (h_pre ++ [Ev.commit ht'' w'' W'', Ev.sample c]) l'' i ps k hlen ha
          | read _ | grind _ | commit _ _ _ | query _ => simp [VerifierProgram.after] at ha
      | read _ | sample _ | grind _ | query _ => simp [VerifierProgram.after] at ha
  · intro l i ps k ha
    cases l with
    | nil => simp [VerifierProgram.after] at ha
    | cons e l' =>
      cases e with
      | commit _ _ _ =>
        simp only [VerifierProgram.after] at ha
        cases l' with
        | nil => simp [VerifierProgram.after] at ha
        | cons e2 l'' =>
          cases e2 with
          | sample _ =>
            simp only [VerifierProgram.after] at ha
            split_ifs at ha with hhw
            exact (hf ()).hAfterQ l'' i ps k ha
          | read _ | grind _ | commit _ _ _ | query _ => simp [VerifierProgram.after] at ha
      | read _ | sample _ | grind _ | query _ => simp [VerifierProgram.after] at ha

private theorem follows_drawN_ret {α : Type} :
    ∀ (k : ℕ) (f : List E → α), Follows (drawN k fun cs => .ret (f cs)) (List.replicate k .smp) := by
  intro k
  induction k with
  | zero => intro f; rfl
  | succ k ih => intro f; exact ⟨rfl, fun c => ih (fun cs => f (c :: cs))⟩

private theorem mchgSubOK_commit_grp {β : Type} (ht wd g k n0 : ℕ)
    (f : List E2 → VerifierProgram β)
    (hsh : n0 < 3 ∧ ht = mchgTreeHt n0 ∧ V.capOfL Cert.levs4 ht wd = 0 ∧
      8 * min (V.occL Cert.levs4 ht wd) wd = mchgLeafBytes n0)
    (hf : ∀ z, MchgSubOK (f z) (n0 + 1)) :
    MchgSubOK (VerifierProgram.readCommitment ht wd >>= fun _ => grp6 g k >>= f) n0 := by
  let restOf : E → VerifierProgram β := fun c0 =>
    (if LeanVM.Protocol.Verifier.powOK g c0 then drawN k (fun cs => .ret (e2OfE c0 :: cs.map e2OfE)) else .fail) >>= f
  have hProgEq : (VerifierProgram.readCommitment ht wd >>= fun _ => grp6 g k >>= f) =
      .commit ht wd (.read fun _ => .sample restOf) := by
    simp only [VerifierProgram.readCommitment, grp6, draws6, VerifierProgram.readScalar,
      Bind.bind, VerifierProgram.bind, restOf]
  have hRestSub : ∀ c0, MchgSubOK (restOf c0) (n0 + 1) := fun c0 => by
    refine mchgSubOK_bind_noCapOpn ?_ hf
    split_ifs
    · exact noCapOpn_of_follows (follows_drawN_ret k _) (by simp [noCapOpnB, List.all_replicate])
    · exact noCapOpn_fail
  rw [hProgEq]
  refine ⟨?_, ?_, ?_⟩
  · intro h_pre l ht' w' k' hn0 ha
    cases l with
    | nil =>
      simp only [VerifierProgram.after, Option.some.injEq, VerifierProgram.commit.injEq] at ha
      obtain ⟨rfl, rfl, rfl⟩ := ha
      rw [List.append_nil, hn0]
      exact ⟨hsh.1, hsh.2.1, hsh.2.2.1, hsh.2.2.2, Or.inr ⟨_, rfl, fun _ => ⟨restOf, rfl⟩⟩⟩
    | cons e l' =>
      cases e with
      | commit ht'' w'' W'' =>
        simp only [VerifierProgram.after] at ha
        split_ifs at ha with hhw
        cases l' with
        | nil => simp [VerifierProgram.after] at ha
        | cons e2 l'' =>
          cases e2 with
          | read x =>
            simp only [VerifierProgram.after] at ha
            cases l'' with
            | nil => simp [VerifierProgram.after] at ha
            | cons e3 l''' =>
              cases e3 with
              | sample c0 =>
                simp only [VerifierProgram.after] at ha
                have hlen : (commits (h_pre ++ [Ev.commit ht'' w'' W'', Ev.read x, Ev.sample c0])).length = n0 + 1 := by
                  rw [VerifierProgram.commits_app]; simp [commits, hn0]
                simpa [List.append_assoc] using (hRestSub c0).hCommit
                  (h_pre ++ [Ev.commit ht'' w'' W'', Ev.read x, Ev.sample c0]) l''' ht' w' k' hlen ha
              | read _ | grind _ | commit _ _ _ | query _ => simp [VerifierProgram.after] at ha
          | sample _ | grind _ | commit _ _ _ | query _ => simp [VerifierProgram.after] at ha
      | read _ | sample _ | grind _ | query _ => simp [VerifierProgram.after] at ha
  · intro h_pre l i ps k' hn0 ha
    cases l with
    | nil => simp [VerifierProgram.after] at ha
    | cons e l' =>
      cases e with
      | commit ht'' w'' W'' =>
        simp only [VerifierProgram.after] at ha
        split_ifs at ha with hhw
        cases l' with
        | nil => simp [VerifierProgram.after] at ha
        | cons e2 l'' =>
          cases e2 with
          | read x =>
            simp only [VerifierProgram.after] at ha
            cases l'' with
            | nil => simp [VerifierProgram.after] at ha
            | cons e3 l''' =>
              cases e3 with
              | sample c0 =>
                simp only [VerifierProgram.after] at ha
                have hlen : (commits (h_pre ++ [Ev.commit ht'' w'' W'', Ev.read x, Ev.sample c0])).length = n0 + 1 := by
                  rw [VerifierProgram.commits_app]; simp [commits, hn0]
                simpa [List.append_assoc] using (hRestSub c0).hQuery
                  (h_pre ++ [Ev.commit ht'' w'' W'', Ev.read x, Ev.sample c0]) l''' i ps k' hlen ha
              | read _ | grind _ | commit _ _ _ | query _ => simp [VerifierProgram.after] at ha
          | sample _ | grind _ | commit _ _ _ | query _ => simp [VerifierProgram.after] at ha
      | read _ | sample _ | grind _ | query _ => simp [VerifierProgram.after] at ha
  · intro l i ps k' ha
    cases l with
    | nil => simp [VerifierProgram.after] at ha
    | cons e l' =>
      cases e with
      | commit _ _ _ =>
        simp only [VerifierProgram.after] at ha
        split_ifs at ha with hhw
        cases l' with
        | nil => simp [VerifierProgram.after] at ha
        | cons e2 l'' =>
          cases e2 with
          | read _ =>
            simp only [VerifierProgram.after] at ha
            cases l'' with
            | nil => simp [VerifierProgram.after] at ha
            | cons e3 l''' =>
              cases e3 with
              | sample c0 =>
                simp only [VerifierProgram.after] at ha
                exact (hRestSub c0).hAfterQ l''' i ps k' ha
              | read _ | grind _ | commit _ _ _ | query _ => simp [VerifierProgram.after] at ha
          | sample _ | grind _ | commit _ _ _ | query _ => simp [VerifierProgram.after] at ha
      | read _ | sample _ | grind _ | query _ => simp [VerifierProgram.after] at ha

private theorem trailingSamples_grp6T (h_pre : List Ev) (x c0 : E) (cs : List E) :
    trailingSamples (h_pre ++ Ev.read x :: Ev.sample c0 :: cs.map Ev.sample) = c0 :: cs := by
  rw [trailingSamples_append_nonSample h_pre _ ⟨Ev.read x, List.mem_cons_self, fun c h => by cases h⟩]
  simp only [trailingSamples]
  rw [if_pos (by simp)]
  congr 1
  clear * -
  induction cs with
  | nil => rfl
  | cons c rest ih => simp [trailingSamples, ih]

private theorem finPS_finB_subOK (w : Lvm6.Subfield32.Deployed.WtE.Wt (0 + 4)) (σ : E2) :
    MchgSubOK (Lvm6.Whir.ladPS Lvm6.Subfield32.Deployed.WtE Lvm6.Whir.chalE2T
      (.fin Lvm6.Subfield32.Deployed.finB) w σ) 3 := by
  unfold Lvm6.Whir.ladPS Lvm6.Whir.finPS
  refine mchgSubOK_bind_noCapOpn (noCapOpn_roundsPT _ _) fun rs =>
    mchgSubOK_bind_noCapOpn (noCapOpn_readFs _) fun s =>
      mchgSubOK_bind_noCapOpn noCapOpn_sep fun _ => ?_
  -- `grpT Tq 2 >>= fun qv => queryOpenings 2 ps >>= fun rows => if ... then chkDirect ... else fail`
  let Fv := Lvm6.Subfield32.Deployed.finB.Fv
  let cont : List E2 → VerifierProgram Bool := fun qv =>
    VerifierProgram.queryOpenings 2 (List.ofFn fun k : Fin 14 => (Lvm6.Whir.fPos Fv qv k : ℕ)) >>= fun rows =>
      if ∀ k, Lvm6.Subfield32.Deployed.finB.fv rs (Lvm6.Whir.fPos Fv qv) rows k =
          (Fv.fpoly s Lvm6.Whir.lane0).eval (Fv.dom (Lvm6.Whir.fPos Fv qv k)) then
        Lvm6.Subfield32.Deployed.finB.chk (Lvm6.Whir.wFolds Lvm6.Subfield32.Deployed.WtE 4 rs w)
          (Lvm6.Whir.foldsC 4 rs σ) s
      else VerifierProgram.fail
  change MchgSubOK (Lvm6.Whir.chalE2T.grpT 30665986917526 2 >>= cont) 3
  have hCont_noC : ∀ qv l ht w' k, (cont qv).after l ≠ some (.commit ht w' k) := by
    intro qv l ht w' k h
    cases l with
    | nil => simp [cont, Bind.bind, VerifierProgram.queryOpenings, VerifierProgram.bind, VerifierProgram.after] at h
    | cons e l' =>
      cases e with
      | query rows =>
        simp only [cont, Bind.bind, VerifierProgram.queryOpenings, VerifierProgram.bind, VerifierProgram.after] at h
        split_ifs at h
        · cases l' <;> simp [Lvm6.Subfield32.Deployed.finB, Lvm6.Subfield32.Deployed.finEOfIS,
            Lvm6.Subfield32.Deployed.chkDirect, VerifierProgram.after] at h
        · cases l' <;> simp [VerifierProgram.after] at h
      | read _ | sample _ | grind _ | commit _ _ _ =>
        simp [cont, Bind.bind, VerifierProgram.queryOpenings, VerifierProgram.bind, VerifierProgram.after] at h
  refine ⟨?_, ?_, ?_⟩
  · intro h_pre l ht w' k _ ha
    rcases VerifierProgram.after_bind_cases cont ha with ⟨q, hq, heq⟩ | ⟨qv, _, l₂, _, _, _, h2⟩
    · cases q with
      | ret qv => exact absurd (by simpa [VerifierProgram.after] using heq.symm) (hCont_noC qv [] ht w' k)
      | commit ht'' w'' k'' => exact absurd hq ((noCapOpn_grpT _ _).noCommit l ht'' w'' k'')
      | fail | grind _ _ | read _ | sample _ | query _ _ _ => simp [VerifierProgram.bind] at heq
    · exact absurd h2 (hCont_noC qv l₂ ht w' k)
  · intro h_pre l i ps k hn0 ha
    rcases VerifierProgram.after_bind_cases cont ha with ⟨q, hq, heq⟩ | ⟨qv, _, l₂, _, _, hl2, h2⟩
    · cases q with
      | ret qv =>
        obtain ⟨hc, x, c0, cs, hlen, hpow, rfl, rfl⟩ := grp6T_after_ret 30665986917526 2 hq
        simp only [cont, Bind.bind, VerifierProgram.queryOpenings, VerifierProgram.bind,
          VerifierProgram.query.injEq] at heq
        obtain ⟨rfl, rfl, -⟩ := heq
        have htr : trailingSamples (h_pre ++ Ev.read x :: Ev.sample c0 :: cs.map Ev.sample) = c0 :: cs :=
          trailingSamples_grp6T h_pre x c0 cs
        rw [htr, VerifierProgram.commits_app, hc, List.append_nil, hn0]
        refine ⟨by decide, by decide, by simp [mchgDrawKq, mchgDrawC], by simp [mchgDrawKq, hlen], ?_, ?_⟩
        · simpa [queryT] using hpow
        · intro r hr
          simp only [List.length_ofFn] at hr
          simp only [List.getElem_ofFn, Lvm6.Whir.fPos, Fv, Lvm6.Subfield32.Deployed.finB,
            Lvm6.Subfield32.Deployed.finEOfIS, Lvm6.Subfield32.Deployed.finE2, Lvm6.Whir.posE2,
            Lvm6.Whir.gv, mchgTreeHt, mchgDrawC, drawDig]
          have hmod : (Lvm6.Whir.e2Nat ((e2OfE c0 :: cs.map e2OfE).getD (r / 5) 0) / (2 ^ 24) ^ (r % 5) % 2 ^ 24) % 2 ^ 24 =
              Lvm6.Whir.e2Nat ((e2OfE c0 :: cs.map e2OfE).getD (r / 5) 0) / (2 ^ 24) ^ (r % 5) % 2 ^ 24 :=
            Nat.mod_eq_of_lt (Nat.mod_lt _ (by positivity))
          rw [hmod]
          have hgd : (e2OfE c0 :: cs.map e2OfE).getD (r / 5) 0 = e2OfE ((c0 :: cs).getD (r / 5) 0) := by
            cases hq' : r / 5 with
            | zero => rfl
            | succ m =>
              have hm : m < cs.length := by omega
              simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_map,
                List.getElem?_eq_getElem hm, Option.map_some, Option.getD_some]
          rw [hgd]
      | query i' ps' k' => exact absurd hq ((noCapOpn_grpT _ _).noQuery l i' ps' k')
      | fail | grind _ _ | read _ | sample _ | commit _ _ _ => simp [VerifierProgram.bind] at heq
    · cases l₂ with
      | nil => exact absurd rfl hl2
      | cons e l₂' =>
        cases e with
        | query rows =>
          simp only [cont, Bind.bind, VerifierProgram.queryOpenings, VerifierProgram.bind, VerifierProgram.after] at h2
          split_ifs at h2
          · cases l₂' <;> simp [Lvm6.Subfield32.Deployed.finB, Lvm6.Subfield32.Deployed.finEOfIS,
              Lvm6.Subfield32.Deployed.chkDirect, VerifierProgram.after] at h2
          · cases l₂' <;> simp [VerifierProgram.after] at h2
        | read _ | sample _ | grind _ | commit _ _ _ =>
          simp [cont, Bind.bind, VerifierProgram.queryOpenings, VerifierProgram.bind, VerifierProgram.after] at h2
  · intro l i ps k ha
    rcases VerifierProgram.after_bind_cases cont ha with ⟨q, hq, heq⟩ | ⟨qv, _, l₂, _, _, hl2, h2⟩
    · cases q with
      | ret qv =>
        simp only [cont, Bind.bind, VerifierProgram.queryOpenings, VerifierProgram.bind,
          VerifierProgram.query.injEq] at heq
        obtain ⟨-, -, rfl⟩ := heq
        refine ⟨fun rows => ?_, fun rows es ht w kc ha' => ?_, fun rows₁ rows₂ es₁ es₂ k₁ k₂ ha1 _ => ?_⟩
        · dsimp only; split_ifs
          · exact .inr (.inl ⟨_, rfl⟩)
          · exact .inr (.inr rfl)
        · dsimp only at ha'; split_ifs at ha'
          · cases es <;> simp [Lvm6.Subfield32.Deployed.finB, Lvm6.Subfield32.Deployed.finEOfIS,
              Lvm6.Subfield32.Deployed.chkDirect, VerifierProgram.after] at ha'
          · cases es <;> simp [VerifierProgram.after] at ha'
        · dsimp only at ha1; split_ifs at ha1
          · cases es₁ <;> simp [Lvm6.Subfield32.Deployed.finB, Lvm6.Subfield32.Deployed.finEOfIS,
              Lvm6.Subfield32.Deployed.chkDirect, VerifierProgram.after] at ha1
          · cases es₁ <;> simp [VerifierProgram.after] at ha1
      | query i' ps' k' => exact absurd hq ((noCapOpn_grpT _ _).noQuery l i' ps' k')
      | fail | grind _ _ | read _ | sample _ | commit _ _ _ => simp [VerifierProgram.bind] at heq
    · cases l₂ with
      | nil => exact absurd rfl hl2
      | cons e l₂' =>
        cases e with
        | query rows =>
          simp only [cont, Bind.bind, VerifierProgram.queryOpenings, VerifierProgram.bind, VerifierProgram.after] at h2
          split_ifs at h2
          · cases l₂' <;> simp [Lvm6.Subfield32.Deployed.finB, Lvm6.Subfield32.Deployed.finEOfIS,
              Lvm6.Subfield32.Deployed.chkDirect, VerifierProgram.after] at h2
          · cases l₂' <;> simp [VerifierProgram.after] at h2
        | read _ | sample _ | grind _ | commit _ _ _ =>
          simp [cont, Bind.bind, VerifierProgram.queryOpenings, VerifierProgram.bind, VerifierProgram.after] at h2

private theorem readFs_bind_after_reads {β : Type} :
    ∀ (n : ℕ) (f : List E2 → VerifierProgram β) (es : List E) (q : VerifierProgram β),
      (Lvm6.Whir.readFs Lvm6.Whir.chalE2T.toChalIface n >>= f).after (es.map Ev.read) = some q →
      (es.length < n ∧ ∃ k', q = .read k') ∨
      (n ≤ es.length ∧ (f ((es.take n).map e2OfE)).after ((es.drop n).map Ev.read) = some q) := by
  intro n
  induction n with
  | zero =>
    intro f es q h
    exact Or.inr ⟨Nat.zero_le _, by simpa [Lvm6.Whir.readFs, Bind.bind, Pure.pure, VerifierProgram.bind] using h⟩
  | succ n ih =>
    intro f es q h
    cases es with
    | nil =>
      refine Or.inl ⟨Nat.zero_lt_succ n, ?_⟩
      simp only [List.map_nil, Lvm6.Whir.readFs, Lvm6.Whir.readF, Lvm6.Whir.chalE2T, Lvm6.Whir.chalE2,
        VerifierProgram.readScalar, Bind.bind, Pure.pure, VerifierProgram.bind, VerifierProgram.after,
        Option.some.injEq] at h
      exact ⟨_, h.symm⟩
    | cons e es' =>
      simp only [List.map_cons, Lvm6.Whir.readFs, Lvm6.Whir.readF, Lvm6.Whir.chalE2T, Lvm6.Whir.chalE2,
        VerifierProgram.readScalar, Bind.bind, Pure.pure, VerifierProgram.bind, VerifierProgram.after,
        VerifierProgram.bind_assoc] at h
      have h' : (Lvm6.Whir.readFs Lvm6.Whir.chalE2T.toChalIface n >>= fun xs => f (e2OfE e :: xs)).after (es'.map Ev.read) = some q := h
      rcases ih (fun xs => f (e2OfE e :: xs)) es' q h' with ⟨hlt, hkr⟩ | ⟨hle, ha⟩
      · exact Or.inl ⟨Nat.succ_lt_succ hlt, hkr⟩
      · exact Or.inr ⟨Nat.succ_le_succ hle, by simpa using ha⟩

private theorem midLevel_subOK {n ℓ n' ℓ' : ℕ}
    (M : Lvm6.Whir.MidLvS E2 Lvm6.Subfield32.Deployed.WtE n ℓ n' ℓ')
    (rest : Lvm6.Whir.LadS E2 Lvm6.Subfield32.Deployed.WtE n' ℓ')
    (i : ℕ) (hi_eq : M.i = i) (hi3 : i < 3) (hi1 : i + 1 < 3)
    (hsh : M.ht = mchgTreeHt (i + 1) ∧ V.capOfL Cert.levs4 M.ht M.wd = 0 ∧
      8 * min (V.occL Cert.levs4 M.ht M.wd) M.wd = mchgLeafBytes (i + 1))
    (hTQ : M.TQ = queryT.getD i 0) (hkq : M.L.kq = mchgDrawKq i)
    (htle : M.L.t ≤ (mchgDrawKq i + 1) * mchgDrawC i)
    (hnBind : 0 < M.nBind)
    (hrowBind : M.rowBind = Lvm6.Subfield32.Deployed.rowsToE2)
    (hpos : ∀ (qv : List E2) (k : Fin M.L.t),
      (Lvm6.Whir.qPos M.L qv k : ℕ) % 2 ^ mchgTreeHt i =
        (drawDig (mchgTreeHt i) (qv.getD (k.val / mchgDrawC i) 0) (k.val % mchgDrawC i)).val)
    (hrest : ∀ w' σ', MchgSubOK (Lvm6.Whir.ladPS Lvm6.Subfield32.Deployed.WtE Lvm6.Whir.chalE2T rest w' σ') (i + 2))
    (w : Lvm6.Subfield32.Deployed.WtE.Wt (0 + ℓ)) (σ : E2) :
    MchgSubOK (Lvm6.Whir.ladPS Lvm6.Subfield32.Deployed.WtE Lvm6.Whir.chalE2T (.mid M rest) w σ) (i + 1) := by
  unfold Lvm6.Whir.ladPS
  refine mchgSubOK_bind_noCapOpn (noCapOpn_roundsPT _ _) fun rs => ?_
  -- Expand `tailP2 >>= fun o => ladPS rest ...` using `VerifierProgram.bind_assoc`
  have hAssoc : (Lvm6.Whir.tailP2 M.L Lvm6.Whir.chalE2T M.ht M.wd M.i M.TO M.TQ M.TLam M.nBind M.rowBind (M.vals rs) >>= fun o =>
        Lvm6.Whir.ladPS Lvm6.Subfield32.Deployed.WtE Lvm6.Whir.chalE2T rest
          (M.wGlue (Lvm6.Whir.wFolds Lvm6.Subfield32.Deployed.WtE ℓ rs w) o)
          (Lvm6.Whir.gluedCSum (Lvm6.Whir.foldsC ℓ rs σ) o.y o.y' o.lam o.cSum)) =
      (Lvm6.Whir.readFs Lvm6.Whir.chalE2T.toChalIface M.L.nh >>= fun hi =>
        VerifierProgram.readCommitment M.ht M.wd >>= fun _ =>
        Lvm6.Whir.chalE2T.sep >>= fun _ =>
        Lvm6.Whir.chalE2T.grpT M.TO ((M.L.ko + 1) + M.L.ko) >>= fun zv =>
        Lvm6.Whir.readF Lvm6.Whir.chalE2T.toChalIface >>= fun y =>
        Lvm6.Whir.readF Lvm6.Whir.chalE2T.toChalIface >>= fun y' =>
        Lvm6.Whir.chalE2T.grpT M.TQ M.L.kq >>= fun qv =>
        VerifierProgram.queryOpenings M.i (List.ofFn fun k => (Lvm6.Whir.qPos M.L qv k : ℕ)) >>= fun rows =>
        Lvm6.Whir.readFs Lvm6.Whir.chalE2T.toChalIface M.nBind >>= fun rb =>
        VerifierProgram.require (rb = M.rowBind rows ∧ rows.length = M.L.t ∧ rows.all (fun r => r.length == 32)) >>= fun _ =>
        Lvm6.Whir.chalE2T.sep >>= fun _ =>
        Lvm6.Whir.chalE2T.grpT M.TLam 0 >>= fun lv =>
        let lam := lv.getD 0 0
        let cSum := ∑ k : Fin M.L.t, lam ^ ((k : ℕ) + 3) * M.vals rs hi (Lvm6.Whir.qPos M.L qv) rows k
        Lvm6.Whir.ladPS Lvm6.Subfield32.Deployed.WtE Lvm6.Whir.chalE2T rest
          (M.wGlue (Lvm6.Whir.wFolds Lvm6.Subfield32.Deployed.WtE ℓ rs w)
            ⟨hi, (Lvm6.Whir.ood2Split M.L (Lvm6.Whir.gv zv)).1, (Lvm6.Whir.ood2Split M.L (Lvm6.Whir.gv zv)).2,
              y, y', Lvm6.Whir.qPos M.L qv, lam, cSum⟩)
          (Lvm6.Whir.gluedCSum (Lvm6.Whir.foldsC ℓ rs σ) y y' lam cSum)) := by
    unfold Lvm6.Whir.tailP2
    have hRetBind : ∀ {α β : Type} (a : α) (f : α → VerifierProgram β),
        VerifierProgram.bind (.ret a) f = f a := fun _ _ => rfl
    simp only [Bind.bind, Pure.pure, VerifierProgram.bind_assoc, hRetBind]
  rw [hAssoc]
  refine mchgSubOK_bind_noCapOpn (noCapOpn_readFs _) fun hi =>
    mchgSubOK_commit_sep M.ht M.wd (i + 1) _ ⟨hi1, hsh⟩ fun _ =>
      mchgSubOK_bind_noCapOpn (noCapOpn_grpT _ _) fun zv =>
        mchgSubOK_bind_noCapOpn noCapOpn_readF fun y =>
          mchgSubOK_bind_noCapOpn noCapOpn_readF fun y' => ?_
  let mkNext : List E2 → List (List K) → List E2 → VerifierProgram Bool := fun qv rows lv =>
    let lam := lv.getD 0 0
    let cSum := ∑ k : Fin M.L.t, lam ^ ((k : ℕ) + 3) * M.vals rs hi (Lvm6.Whir.qPos M.L qv) rows k
    Lvm6.Whir.ladPS Lvm6.Subfield32.Deployed.WtE Lvm6.Whir.chalE2T rest
      (M.wGlue (Lvm6.Whir.wFolds Lvm6.Subfield32.Deployed.WtE ℓ rs w)
        ⟨hi, (Lvm6.Whir.ood2Split M.L (Lvm6.Whir.gv zv)).1, (Lvm6.Whir.ood2Split M.L (Lvm6.Whir.gv zv)).2,
          y, y', Lvm6.Whir.qPos M.L qv, lam, cSum⟩)
      (Lvm6.Whir.gluedCSum (Lvm6.Whir.foldsC ℓ rs σ) y y' lam cSum)
  let afterQ : List E2 → List (List K) → VerifierProgram Bool := fun qv rows =>
    Lvm6.Whir.readFs Lvm6.Whir.chalE2T.toChalIface M.nBind >>= fun rb =>
    VerifierProgram.require (rb = M.rowBind rows ∧ rows.length = M.L.t ∧ rows.all (fun r => r.length == 32)) >>= fun _ =>
    Lvm6.Whir.chalE2T.sep >>= fun _ =>
    Lvm6.Whir.chalE2T.grpT M.TLam 0 >>= fun lv =>
    mkNext qv rows lv
  let cont : List E2 → VerifierProgram Bool := fun qv =>
    VerifierProgram.queryOpenings M.i (List.ofFn fun k => (Lvm6.Whir.qPos M.L qv k : ℕ)) >>= afterQ qv
  have hAfterSub : ∀ qv rows, MchgSubOK (afterQ qv rows) (i + 2) := fun qv rows =>
    mchgSubOK_bind_noCapOpn (noCapOpn_readFs _) fun _ =>
      mchgSubOK_bind_noCapOpn (noCapOpn_require _) fun _ =>
        mchgSubOK_bind_noCapOpn noCapOpn_sep fun _ =>
          mchgSubOK_bind_noCapOpn (noCapOpn_grpT _ _) fun _ => hrest _ _
  refine ⟨?_, ?_, ?_⟩
  · intro h_pre l ht' w' k hn0 ha
    rcases VerifierProgram.after_bind_cases cont ha with ⟨q, hq, heq⟩ | ⟨qv, l₁, l₂, rfl, h1, hl2, h2⟩
    · cases q with
      | ret qv => simp [cont, VerifierProgram.queryOpenings, VerifierProgram.bind] at heq
      | commit ht'' w'' k'' => exact absurd hq ((noCapOpn_grpT _ _).noCommit l ht'' w'' k'')
      | fail | grind _ _ | read _ | sample _ | query _ _ _ => simp [VerifierProgram.bind] at heq
    · cases l₂ with
      | nil => exact absurd rfl hl2
      | cons e l₂' =>
        cases e with
        | query rows =>
          simp only [cont, VerifierProgram.queryOpenings, VerifierProgram.bind, VerifierProgram.after] at h2
          have hlen : (commits (h_pre ++ l₁ ++ [Ev.query rows])).length = i + 2 := by
            rw [VerifierProgram.commits_app, VerifierProgram.commits_app,
              (noCapOpn_grpT _ _).retNC l₁ qv h1]; simp [commits, hn0]
          simpa [List.append_assoc] using (hAfterSub qv rows).hCommit (h_pre ++ l₁ ++ [Ev.query rows]) l₂' ht' w' k hlen h2
        | read _ | sample _ | grind _ | commit _ _ _ =>
          simp [cont, VerifierProgram.queryOpenings, VerifierProgram.bind, VerifierProgram.after] at h2
  · intro h_pre l i' ps k hn0 ha
    rcases VerifierProgram.after_bind_cases cont ha with ⟨q, hq, heq⟩ | ⟨qv, l₁, l₂, rfl, h1, hl2, h2⟩
    · cases q with
      | ret qv =>
        obtain ⟨hc, x, c0, cs, hlen, hpow, rfl, rfl⟩ := grp6T_after_ret M.TQ M.L.kq hq
        simp only [cont, VerifierProgram.queryOpenings, VerifierProgram.bind,
          VerifierProgram.query.injEq] at heq
        obtain ⟨rfl, rfl, -⟩ := heq
        have htr : trailingSamples (h_pre ++ Ev.read x :: Ev.sample c0 :: cs.map Ev.sample) = c0 :: cs :=
          trailingSamples_grp6T h_pre x c0 cs
        rw [htr, VerifierProgram.commits_app, hc, List.append_nil, hn0, hi_eq]
        refine ⟨hi3, by omega, by simpa using htle, by simp [hlen, hkq], by rwa [← hTQ], ?_⟩
        intro r hr
        simp only [List.length_ofFn] at hr
        simp only [List.getElem_ofFn]
        rw [hpos (e2OfE c0 :: cs.map e2OfE) ⟨r, hr⟩]
        have hdiv : r / mchgDrawC i < mchgDrawKq i + 1 := by
          have hcpos : 0 < mchgDrawC i := by
            rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> decide
          exact (Nat.div_lt_iff_lt_mul hcpos).mpr (lt_of_lt_of_le hr htle)
        have hgd : (e2OfE c0 :: cs.map e2OfE).getD (r / mchgDrawC i) 0 = e2OfE ((c0 :: cs).getD (r / mchgDrawC i) 0) := by
          cases hq' : r / mchgDrawC i with
          | zero => rfl
          | succ m =>
            have hm : m < cs.length := by omega
            simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_map,
              List.getElem?_eq_getElem hm, Option.map_some, Option.getD_some]
        rw [hgd]
      | query i'' ps'' k'' => exact absurd hq ((noCapOpn_grpT _ _).noQuery l i'' ps'' k'')
      | fail | grind _ _ | read _ | sample _ | commit _ _ _ => simp [VerifierProgram.bind] at heq
    · cases l₂ with
      | nil => exact absurd rfl hl2
      | cons e l₂' =>
        cases e with
        | query rows =>
          simp only [cont, VerifierProgram.queryOpenings, VerifierProgram.bind, VerifierProgram.after] at h2
          have hlen : (commits (h_pre ++ l₁ ++ [Ev.query rows])).length = i + 2 := by
            rw [VerifierProgram.commits_app, VerifierProgram.commits_app,
              (noCapOpn_grpT _ _).retNC l₁ qv h1]; simp [commits, hn0]
          simpa [List.append_assoc] using (hAfterSub qv rows).hQuery (h_pre ++ l₁ ++ [Ev.query rows]) l₂' i' ps k hlen h2
        | read _ | sample _ | grind _ | commit _ _ _ =>
          simp [cont, VerifierProgram.queryOpenings, VerifierProgram.bind, VerifierProgram.after] at h2
  · intro l i' ps k ha
    rcases VerifierProgram.after_bind_cases cont ha with ⟨q, hq, heq⟩ | ⟨qv, _, l₂, _, _, hl2, h2⟩
    · cases q with
      | ret qv =>
        simp only [cont, VerifierProgram.queryOpenings, VerifierProgram.bind,
          VerifierProgram.query.injEq] at heq
        obtain ⟨-, -, rfl⟩ := heq
        have hsep : ∀ rows, (Lvm6.Whir.chalE2T.sep.bind fun _ => (Lvm6.Whir.chalE2T.grpT M.TLam 0).bind fun lv => mkNext qv rows lv) =
            .sample (fun _ => (Lvm6.Whir.chalE2T.grpT M.TLam 0).bind fun lv => mkNext qv rows lv) := fun _ => by
          simp only [Lvm6.Whir.chalE2T, Lvm6.Whir.chalE2, Lvm.E2V.e2Sep, VerifierProgram.sampleChallenge,
            Bind.bind, Pure.pure, VerifierProgram.bind]
        refine ⟨fun rows => ?_, fun rows es ht' w' kc haC => ?_, fun rows₁ rows₂ es₁ es₂ k₁ k₂ ha1 ha2 => ?_⟩
        · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hnBind)
          simp only [afterQ, hm, Lvm6.Whir.readFs, Lvm6.Whir.readF, Lvm6.Whir.chalE2T, Lvm6.Whir.chalE2,
            VerifierProgram.readScalar, Bind.bind, Pure.pure, VerifierProgram.bind]
          exact .inl ⟨_, rfl⟩
        · rcases readFs_bind_after_reads M.nBind _ es (.commit ht' w' kc) haC with ⟨_, _, hEq⟩ | ⟨_, hpost⟩
          · cases hEq
          · simp only [VerifierProgram.require, Bind.bind, Pure.pure] at hpost
            split_ifs at hpost <;> simp only [VerifierProgram.bind] at hpost
            · rw [hsep rows] at hpost
              cases hd : es.drop M.nBind <;> simp [hd, VerifierProgram.after] at hpost
            · cases hd : es.drop M.nBind <;> simp [hd, VerifierProgram.after] at hpost
        · rcases readFs_bind_after_reads M.nBind _ es₁ (.sample k₁) ha1 with ⟨_, _, hEq⟩ | ⟨hle1, hpost1⟩
          · cases hEq
          · rcases readFs_bind_after_reads M.nBind _ es₂ (.sample k₂) ha2 with ⟨_, _, hEq⟩ | ⟨hle2, hpost2⟩
            · cases hEq
            · simp only [VerifierProgram.require, Bind.bind, Pure.pure] at hpost1 hpost2
              split_ifs at hpost1 with hcond1 <;> simp only [VerifierProgram.bind] at hpost1
              · split_ifs at hpost2 with hcond2 <;> simp only [VerifierProgram.bind] at hpost2
                · rw [hsep rows₁] at hpost1; rw [hsep rows₂] at hpost2
                  cases hd1 : es₁.drop M.nBind with
                  | cons _ _ => rw [hd1] at hpost1; simp [VerifierProgram.after] at hpost1
                  | nil =>
                    cases hd2 : es₂.drop M.nBind with
                    | cons _ _ => rw [hd2] at hpost2; simp [VerifierProgram.after] at hpost2
                    | nil =>
                      have hlen1 : es₁.length = M.nBind := by
                        have := List.drop_eq_nil_iff.mp hd1; omega
                      have hlen2 : es₂.length = M.nBind := by
                        have := List.drop_eq_nil_iff.mp hd2; omega
                      refine ⟨by omega, fun hes => ?_⟩
                      subst hes
                      rw [hd1] at hpost1; rw [hd2] at hpost2
                      simp only [List.map_nil, VerifierProgram.after, Option.some.injEq,
                        VerifierProgram.sample.injEq] at hpost1 hpost2
                      have hrows_eq : rows₁ = rows₂ := by
                        have hb1 := hcond1.1
                        have hb2 := hcond2.1
                        rw [hrowBind] at hb1 hb2
                        exact Lvm6.Subfield32.Deployed.rowsToE2_inj
                          (hcond1.2.1.trans hcond2.2.1.symm)
                          (fun r hr => of_decide_eq_true (by
                            simpa using List.all_eq_true.mp hcond1.2.2 r hr))
                          (fun r hr => of_decide_eq_true (by
                            simpa using List.all_eq_true.mp hcond2.2.2 r hr))
                          (hb1.symm.trans hb2)
                      rw [← hpost1, ← hpost2, hrows_eq]
                · cases hd2 : es₂.drop M.nBind <;> simp [hd2, VerifierProgram.after] at hpost2
              · cases hd1 : es₁.drop M.nBind <;> simp [hd1, VerifierProgram.after] at hpost1
      | query i'' ps'' k'' => exact absurd hq ((noCapOpn_grpT _ _).noQuery l i'' ps'' k'')
      | fail | grind _ _ | read _ | sample _ | commit _ _ _ => simp [VerifierProgram.bind] at heq
    · cases l₂ with
      | nil => exact absurd rfl hl2
      | cons e l₂' =>
        cases e with
        | query rows =>
          simp only [cont, VerifierProgram.queryOpenings, VerifierProgram.bind, VerifierProgram.after] at h2
          exact (hAfterSub qv rows).hAfterQ l₂' i' ps k h2
        | read _ | sample _ | grind _ | commit _ _ _ =>
          simp [cont, VerifierProgram.queryOpenings, VerifierProgram.bind, VerifierProgram.after] at h2

private theorem whirPB_subOK (cl : StackClaim6) : MchgSubOK (Lvm6.Subfield32.Deployed.whirPB cl) 1 := by
  unfold Lvm6.Subfield32.Deployed.whirPB Lvm6.Subfield32.Deployed.ladB
  refine midLevel_subOK Lvm6.Subfield32.Deployed.midB0L _ 0 rfl (by decide) (by decide)
    ⟨rfl, by decide +kernel, by decide +kernel⟩ rfl rfl (by decide) (by decide) rfl ?_ ?_ _ _
  · intro qv k
    simp only [Lvm6.Whir.qPos, Lvm6.Subfield32.Deployed.midB0L, Lvm6.Subfield32.Deployed.midEOfWS,
      Lvm6.Subfield32.Deployed.tailE2, Lvm6.Whir.posE2, mchgTreeHt, mchgDrawC, drawDig]
    exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by positivity))
  · intro w1 σ1
    refine midLevel_subOK Lvm6.Subfield32.Deployed.midB1 _ 1 rfl (by decide) (by decide)
      ⟨rfl, by decide +kernel, by decide +kernel⟩ rfl rfl (by decide) (by decide) rfl ?_
      (fun w2 σ2 => finPS_finB_subOK w2 σ2) w1 σ1
    intro qv k
    simp only [Lvm6.Whir.qPos, Lvm6.Subfield32.Deployed.midB1, Lvm6.Subfield32.Deployed.midEOfWS,
      Lvm6.Subfield32.Deployed.tailE2, Lvm6.Whir.posE2, mchgTreeHt, mchgDrawC, drawDig]
    exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by positivity))

private theorem P2_subOK (x : List UInt8) : MchgSubOK (Lvm6.Subfield32.Snd.P₂ x) 0 := by
  unfold Lvm6.Subfield32.Snd.P₂ Lvm6.Subfield32.SpecB.progB Lvm6.Subfield32.SpecB.restB
  have hNoSp : NoCapOpn Lvm6.SPB.spongeBodyB :=
    noCapOpn_of_follows (Lvm6.SPB.spongeBodyB_follows (levsB P17B)) (by decide +kernel)
  have hNoTy : NoCapOpn (Lvm6.PhB.typedProgB (V.iBdep (hdrView P17B x)).Ti0 (V.iBdep (hdrView P17B x)).Ti1
      (V.iBdep (hdrView P17B x)).pwA (V.iBdep (hdrView P17B x)).pwB (V.iBdep (hdrView P17B x)).acc) :=
    noCapOpn_of_follows (Lvm6.PhB.typedProgB_follows _ _ _ _ _ (levsB P17B)) (by decide +kernel)
  have hNoFb : ∀ sp o, NoCapOpn (Lvm6.ProgB.frobEndB sp o) := fun sp o =>
    noCapOpn_of_follows (Lvm6.frobEndB_follows (levsB P17B) sp o) (by decide +kernel)
  have hNoRg : ∀ fb cs, NoCapOpn (Lvm6.ProgB.ringPhaseB P17B fb cs) := fun fb cs =>
    noCapOpn_of_follows (Lvm6.ringPhaseB_follows P17B (levsB P17B) fb cs) (by decide +kernel)
  have hNoE2R : NoCapOpn Lvm.E2V.e2Read := noCapOpn_readF
  have hComEq : (Lvm6.ProgB.commitB >>= fun c =>
      Lvm6.SPB.spongeBodyB >>= fun s =>
      Lvm6.PhB.typedProgB (V.iBdep (hdrView P17B x)).Ti0 (V.iBdep (hdrView P17B x)).Ti1
        (V.iBdep (hdrView P17B x)).pwA (V.iBdep (hdrView P17B x)).pwB (V.iBdep (hdrView P17B x)).acc >>= fun o =>
      Lvm6.ProgB.frobEndB s.spClaim o >>= fun fb =>
      VerifierProgram.require (1 + (c.1 :: c.2 :: (s.claims ++ Lvm6.Subfield32.Snd.tyB V.iBdep (hdrView P17B x) o)).length ≤ P17B.J₀) >>= fun _ =>
      Lvm6.ProgB.ringPhaseB P17B fb (c.1 :: c.2 :: (s.claims ++ Lvm6.Subfield32.Snd.tyB V.iBdep (hdrView P17B x) o)) >>= fun cl =>
      Lvm6.Subfield32.Deployed.whirPB cl) =
      (VerifierProgram.readCommitment 26 32 >>= fun _ =>
        grp6 (P17B.lvl 0).gOod (2 * P17B.M - 1) >>= fun z =>
        Lvm.E2V.e2Read >>= fun y => Lvm.E2V.e2Read >>= fun y' =>
        Lvm6.SPB.spongeBodyB >>= fun s =>
        Lvm6.PhB.typedProgB (V.iBdep (hdrView P17B x)).Ti0 (V.iBdep (hdrView P17B x)).Ti1
          (V.iBdep (hdrView P17B x)).pwA (V.iBdep (hdrView P17B x)).pwB (V.iBdep (hdrView P17B x)).acc >>= fun o =>
        Lvm6.ProgB.frobEndB s.spClaim o >>= fun fb =>
        VerifierProgram.require (1 + (((fun pt => eqPt (z.take P17B.M) pt, y) ::
          (fun pt => eqPt (z.drop P17B.M) pt, y') ::
          (s.claims ++ Lvm6.Subfield32.Snd.tyB V.iBdep (hdrView P17B x) o))).length ≤ P17B.J₀) >>= fun _ =>
        Lvm6.ProgB.ringPhaseB P17B fb
          (((fun pt => eqPt (z.take P17B.M) pt, y) ::
            (fun pt => eqPt (z.drop P17B.M) pt, y') ::
            (s.claims ++ Lvm6.Subfield32.Snd.tyB V.iBdep (hdrView P17B x) o))) >>= fun cl =>
        Lvm6.Subfield32.Deployed.whirPB cl) := by
    unfold Lvm6.ProgB.commitB
    have hRetBind : ∀ {α β : Type} (a : α) (f : α → VerifierProgram β),
        VerifierProgram.bind (.ret a) f = f a := fun _ _ => rfl
    simp only [Bind.bind, Pure.pure, VerifierProgram.bind_assoc, hRetBind]
    rfl
  rw [hComEq]
  refine mchgSubOK_commit_grp 26 32 (P17B.lvl 0).gOod (2 * P17B.M - 1) 0 _
    ⟨by decide, rfl, by decide +kernel, by decide +kernel⟩ fun _ =>
      mchgSubOK_bind_noCapOpn hNoE2R fun _ =>
        mchgSubOK_bind_noCapOpn hNoE2R fun _ =>
          mchgSubOK_bind_noCapOpn hNoSp fun _ =>
            mchgSubOK_bind_noCapOpn hNoTy fun _ =>
              mchgSubOK_bind_noCapOpn (hNoFb _ _) fun _ =>
                mchgSubOK_bind_noCapOpn (noCapOpn_require _) fun _ =>
                  mchgSubOK_bind_noCapOpn (hNoRg _ _) fun cl => whirPB_subOK cl

end MchgProgOKProof

/-- **Full `MchgProgOK` structural certificate** for the deployed three-shape union scheme (`scheme4` with `Subfield32.Snd.P₂`). -/
theorem mchgProgOK_scheme4 (Φ : Phases) (vk : Digest) (ok₂ : Digest → List UInt8 → Bool) :
    MchgProgOK (scheme4 Φ vk Lvm6.Subfield32.Snd.P₂ ok₂) mode4 := by
  have hP : ∀ x, mode4 x = .mchg → (scheme4 Φ vk Lvm6.Subfield32.Snd.P₂ ok₂).P x = Lvm6.Subfield32.Snd.P₂ x := by
    intro x hmx
    have hxb : isBH x = true := by
      unfold mode4 at hmx; cases hb : isBH x <;> simp [hb] at hmx ⊢
    show (if isBH x = true then Lvm6.Subfield32.Snd.P₂ x else _) = _
    rw [hxb]; rfl
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · intro x _ hmx l b k h
    rw [hP x hmx] at h
    exact Lvm6.Whir.noGrind_after (@Follows.noGrind Bool (Lvm6.Subfield32.Snd.P₂ x) _ (Lvm6.Subfield32.Snd.followsP₂ x)) h
  · intro x _ hmx h _ ht w k _ ha
    rw [hP x hmx] at ha
    simpa [Cert.scheme4, UB.mk3, Scheme.atS] using (P2_subOK x).hCommit [] h ht w k rfl ha
  · intro x _ hmx h _ i ps k _ ha
    rw [hP x hmx] at ha
    simpa using (P2_subOK x).hQuery [] h i ps k rfl ha
  · intro x _ hmx h _ i ps k _ ha
    rw [hP x hmx] at ha
    exact (P2_subOK x).hAfterQ h i ps k ha

/-! ## 7. `SameNQ` transport lemmas for Shape-B extraction & descent -/

theorem SameNQ.evSrcB {S : Scheme} {π : Proof} {L : Log} {srcs : List Src} {h₁ h₂ : List Ev}
    (hf : List.Forall₂ (XB.EvSrcB S π L) srcs h₁) (hs : SameNQ h₁ h₂) :
    List.Forall₂ (XB.EvSrcB S π L) srcs h₂ := by
  induction hf generalizing h₂ with
  | nil => cases hs; exact .nil
  | @cons s e₁ srcs' h₁' hse _ ih =>
    cases hs with
    | @cons _ e₂ _ h₂' he hs' =>
      refine List.Forall₂.cons ?_ (ih hs')
      cases s <;> cases e₁ <;> cases e₂ <;> simp [XB.EvSrcB, EvSameNQ] at hse he ⊢
      · rwa [← he]
      · rwa [← he]

theorem SameNQ.map_evVal {h₁ h₂ : List Ev} (hs : SameNQ h₁ h₂) :
    h₁.map Lvm6.Whir.evVal = h₂.map Lvm6.Whir.evVal := by
  induction hs with
  | nil => rfl
  | @cons e₁ e₂ _ _ he _ ih =>
    cases e₁ <;> cases e₂ <;> simp [EvSameNQ, Lvm6.Whir.evVal] at he ⊢
    all_goals first | (subst he; exact ⟨rfl, ih⟩) | exact ⟨rfl, ih⟩ | exact ih

theorem SameNQ.firstCommit_eq {h₁ h₂ : List Ev} (hs : SameNQ h₁ h₂) :
    Lvm6.Whir.firstCommit h₁ = Lvm6.Whir.firstCommit h₂ := by
  induction hs with
  | nil => rfl
  | @cons e₁ e₂ _ _ he _ ih =>
    cases e₁ <;> cases e₂ <;> simp [EvSameNQ, Lvm6.Whir.firstCommit] at he ⊢ <;> omega

theorem SameNQ.hasOodB_iff {h₁ h₂ : List Ev} (hs : SameNQ h₁ h₂) :
    Lvm6.Whir.HasOodB h₁ ↔ Lvm6.Whir.HasOodB h₂ := by
  simp only [Lvm6.Whir.HasOodB, SameNQ.commits_eq hs, SameNQ.firstCommit_eq hs, hs.length_eq]

theorem SameNQ.claim0B_eq {h₁ h₂ : List Ev} (hs : SameNQ h₁ h₂) :
    Lvm6.Whir.claim0B h₁ = Lvm6.Whir.claim0B h₂ := by
  have hm := SameNQ.map_evVal hs
  have hf := SameNQ.firstCommit_eq hs
  unfold Lvm6.Whir.claim0B Lvm6.Whir.oodZB Lvm6.Whir.oodYB
  rw [hf, List.map_take, List.map_drop, hm, ← List.map_drop, ← List.map_take]
  have hget : h₁[Lvm6.Whir.firstCommit h₂ + 46]?.map Lvm6.Whir.evVal =
      h₂[Lvm6.Whir.firstCommit h₂ + 46]?.map Lvm6.Whir.evVal := by
    rw [← List.getElem?_map, hm, List.getElem?_map]
  rw [hget]

theorem SameNQ.claim1B_eq {h₁ h₂ : List Ev} (hs : SameNQ h₁ h₂) :
    Lvm6.Whir.claim1B h₁ = Lvm6.Whir.claim1B h₂ := by
  have hm := SameNQ.map_evVal hs
  have hf := SameNQ.firstCommit_eq hs
  unfold Lvm6.Whir.claim1B Lvm6.Whir.oodZB1 Lvm6.Whir.oodYB1
  rw [hf, List.map_take, List.map_drop, hm, ← List.map_drop, ← List.map_take]
  have hget : h₁[Lvm6.Whir.firstCommit h₂ + 47]?.map Lvm6.Whir.evVal =
      h₂[Lvm6.Whir.firstCommit h₂ + 47]?.map Lvm6.Whir.evVal := by
    rw [← List.getElem?_map, hm, List.getElem?_map]
  rw [hget]

theorem SameNQ.ballDB_eq {h₁ h₂ : List Ev} (hs : SameNQ h₁ h₂) :
    Lvm6.Subfield32.Deployed.ballDB h₁ = Lvm6.Subfield32.Deployed.ballDB h₂ := by
  simp only [Lvm6.Subfield32.Deployed.ballDB, Lvm6.Whir.ballS, SameNQ.commits_eq hs]

theorem SameNQ.candsDB_eq {h₁ h₂ : List Ev} (hs : SameNQ h₁ h₂) :
    Lvm6.Subfield32.Deployed.candsDB h₁ = Lvm6.Subfield32.Deployed.candsDB h₂ := by
  simp only [Lvm6.Subfield32.Deployed.candsDB, SameNQ.ballDB_eq hs, SameNQ.claim0B_eq hs, SameNQ.claim1B_eq hs]

theorem SameNQ.pinnedDB_iff {h₁ h₂ : List Ev} (hs : SameNQ h₁ h₂) :
    Lvm6.Subfield32.Deployed.pinnedDB h₁ ↔ Lvm6.Subfield32.Deployed.pinnedDB h₂ := by
  simp only [Lvm6.Subfield32.Deployed.pinnedDB, SameNQ.hasOodB_iff hs, SameNQ.candsDB_eq hs]

theorem SameNQ.extB_iff (i : Lvm6.ProgB.InstB) {h₁ h₂ : List Ev} (hs : SameNQ h₁ h₂) :
    Lvm6.Subfield32.Snd.ExtB i h₁ ↔ Lvm6.Subfield32.Snd.ExtB i h₂ := by
  simp only [Lvm6.Subfield32.Snd.ExtB, Lvm6.Subfield32.Deployed.IDBc, Lvm6.Subfield32.Deployed.IDB,
    SameNQ.pinnedDB_iff hs, SameNQ.candsDB_eq hs]

open Classical in
theorem SameNQ.pick6_IDB {h₁ h₂ : List Ev} (hs : SameNQ h₁ h₂) :
    pick6 Lvm6.Subfield32.Deployed.IDB h₁ = pick6 Lvm6.Subfield32.Deployed.IDB h₂ := by
  have hc := SameNQ.candsDB_eq hs
  unfold pick6
  simp only [Lvm6.Subfield32.Deployed.IDB]
  exact congrArg (fun S : Set Stack => if hq : ∃ q, q ∈ S then Classical.choose hq else fun _ => 0) hc

#print axioms mchgProgOK_scheme4
end Lvm6.BipBridge
