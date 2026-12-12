/-
  CryptoOps RECURSION (2026-12-11), Shape-B certificate work at T24 on PR #78 (`85abf755`): the T24 step-16
  program's knowledge certificate up to the node extraction.

  * `tabsB24_τL`, **`staticB24`**: the static facts `PhB.StaticB` of R11's T24 instance `iBfast24 Ti` at every
    header, from `Ti.Ok`, `Ti.MapsFit L6` and the tables' heights (Codex's `StaticFacts24.layout/one/maps` and
    `mbTOf24_τ` give these at the deployed `tiOfLM24 lay (progMbT24 lay)`).
  * **`SIB24`**: PR #78's `SIB` at T24: the phase specification of R11's frozen T24 program `P₂24 Ti`, at `εI6`,
    with the T24 extraction predicate `Lvm6.VB.T24H.ExtB` (`T24HSpec.specB`).
  * **`KBcompact24`**: PR #78's `KBcompactG` at T24: a knowledge certificate of
    `schemeBU Φ vk (P₂24 Ti) (ok₂24 Ti vk)` into any relation `R`, at `ε = 0`, `εB = εI6`, given the node
    extraction `hext` (`ok₂24` and the T24 `ExtB` give `R c (wit c x h)`). At the T24 submission `R` is
    `Rel (accV VS24 vk)` and `hext` is `extractB_compact24`, which needs the T24 node semantics (PR #78's
    `NodeB.nodeB` at T24: Codex's `NodeSound24`/`copyAcc` side, plus this package's `hbus_view24`,
    `view_sOfB24`, `childB_view24`).

  Model-assisted (claude-opus-5-5); human-directed.
-/
import T24HSpec
import T24HBus

set_option autoImplicit false

namespace Lvm6.VB.T24H

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.T Lvm6.Cert
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ty (phiVarsE TInst6)
open Lvm6.VB (hngOf ok_schemeBU)
open scoped NNReal ENNReal

theorem tabsB24_τL (Ti : TInst6) (hτ : ∀ t ∈ Ti.mbT, t.τ ≤ Lvm6.Node.Mb.mbτMax) :
    ∀ t ∈ V.T24B.tabsB24 Ti, t.τ ≤ PhB.LB.μ := by
  intro t ht
  rcases List.mem_append.mp ht with h | h <;>
  · obtain ⟨t0, h0, rfl⟩ := List.mem_map.mp h
    exact (hτ t0 h0).trans (by decide)

/-- **The T24 instance's static facts at every header** (PR #78's `staticB`). -/
theorem staticB24 (Ti : TInst6) (hok : Ti.Ok) (hmaps : Ti.MapsFit Ty.L6)
    (hτ : ∀ t ∈ Ti.mbT, t.τ ≤ Lvm6.Node.Mb.mbτMax) (x : Hdr) :
    PhB.StaticB (V.T24B.iBfast24 Ti x).Ti (V.T24B.iBfast24 Ti x).tabs (V.T24B.iBfast24 Ti x).acc :=
  ⟨tabsB24_τL Ti hτ, hok, hmaps, V.accFix_len x⟩

/-- **The phase specification of the T24 shape-B program** (PR #78's `SIB` at T24, at `εI6`). -/
noncomputable def SIB24 (Ti : TInst6)
    (hs : ∀ x : Hdr, PhB.StaticB (V.T24B.iBfast24 Ti x).Ti (V.T24B.iBfast24 Ti x).tabs (V.T24B.iBfast24 Ti x).acc)
    (x : List UInt8) :
    Spec (VB.R11F.P₂24 Ti x) (fun h ↦ h = [])
      (fun b h ↦ b = true → ExtB (V.T24B.iBfast24 Ti (hdrView P17B x)) h ∧ RGB h) ((εI6 : ℝ≥0) : ℝ≥0∞) 0 0 :=
  (specB (V.T24B.iBfast24 Ti) x (hs _)).mono (fun _ h ↦ h) (fun _ _ h ↦ h) εI6_eq.ge le_rfl le_rfl

set_option maxRecDepth 4000 in
/-- **The T24 shape-B knowledge certificate** (PR #78's `KBcompactG` at T24), given the node extraction. -/
noncomputable def KBcompact24 (Ti : TInst6) (Φ : Phases) (vk : Digest)
    (hs : ∀ x : Hdr, PhB.StaticB (V.T24B.iBfast24 Ti x).Ti (V.T24B.iBfast24 Ti x).tabs (V.T24B.iBfast24 Ti x).acc)
    (R : Digest → Wit → Prop) (wit : Digest → List UInt8 → List Ev → Wit)
    (hext : ∀ {c : Digest} {x : List UInt8} {h : List Ev}, VB.R11F.ok₂24 Ti vk c x = true →
      ExtB (V.T24B.iBfast24 Ti (hdrView P17B x)) h → R c (wit c x h)) :
    KCert (schemeBU Φ vk (VB.R11F.P₂24 Ti) (VB.R11F.ok₂24 Ti vk)) R :=
  kcertOfInv (S := schemeBU Φ vk (VB.R11F.P₂24 Ti) (VB.R11F.ok₂24 Ti vk)) (εI := εI6) (εL := 0)
    (Ext := fun x h ↦ ExtB (V.T24B.iBfast24 Ti (hdrView P17B x)) h ∧ RGB h)
    (SIB24 Ti hs) zero_le_εI6
    (hngOf (VB.R11F.P₂24 Ti) fun x ↦
      @Follows.noGrind Bool (VB.R11F.P₂24 Ti x) _ (VB.R11F.followsP₂24 Ti x))
    (fun _ _ ↦ False) (fun _ ↦ not_false) (fun _ _ _ _ ↦ not_false) (fun _ _ _ _ _ ↦ not_false)
    (fun _ _ _ _ _ ↦ by rw [esc_of_forall (fun _ => not_false)]; exact zero_le)
    ((add_zero εI6).trans_lt εI6_lt_one)
    wit
    (fun {c x _} hok _ _ hE _ _ ↦
      hext ((ok_schemeBU Φ vk (VB.R11F.P₂24 Ti) (VB.R11F.ok₂24 Ti vk) c x).symm.trans hok) hE.1)

theorem KBcompact24_errors (Ti : TInst6) (Φ : Phases) (vk : Digest)
    (hs : ∀ x : Hdr, PhB.StaticB (V.T24B.iBfast24 Ti x).Ti (V.T24B.iBfast24 Ti x).tabs (V.T24B.iBfast24 Ti x).acc)
    (R : Digest → Wit → Prop) (wit : Digest → List UInt8 → List Ev → Wit)
    (hext : ∀ {c : Digest} {x : List UInt8} {h : List Ev}, VB.R11F.ok₂24 Ti vk c x = true →
      ExtB (V.T24B.iBfast24 Ti (hdrView P17B x)) h → R c (wit c x h)) :
    (KBcompact24 Ti Φ vk hs R wit hext).ε = 0 ∧ (KBcompact24 Ti Φ vk hs R wit hext).εB = εI6 + 0 :=
  ⟨rfl, rfl⟩

end Lvm6.VB.T24H
