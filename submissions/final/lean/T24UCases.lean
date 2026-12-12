/-
  CryptoOps RECURSION R12 (2026-12-12): the two SNARK cases of the T24 union certificate, for any child and shape-B
  certificates (PR #78's `extA3T` and the shape-B branch of `certifiedCompactG`, at T24).

  Model-assisted (claude-opus-5-5); human-directed. Lineage: PR #78 (`certifiedCompactG`, `descendsBC`, `hdrTapeBC`,
  `hdrKey6_eq_of_front`), Codex G3 (`ex_hdr24`, `hdrKey24_of_Ex`, `childStepSpec24`), R11F (`SIB24`, `hdrB_of_ok24`),
  R12 (`T24UScheme`, `T24UExt`).
-/
import T24UScheme
import T24UExt
import T24HCert

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

namespace Lvm6.Cert.T24U

open RecursionFast Lvm Lvm.T Lvm.FS Lvm.FST LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Cert

/-- The T24 shape-B program commits only at shape B's levels (stated as `V3T24_on` takes it). -/
theorem hFB24 (Ti : Ty.TInst6) : ∀ x, isBH x = true →
    CommitsIn (fun ht w => Op.cap ht w ∈ opsOf (levsB P17B) (sched6B P17B)) (VB.R11F.P₂24 Ti x) := by
  intro x _
  have hF := VB.R11F.followsP₂24 Ti x
  generalize VB.R11F.P₂24 Ti x = q at hF ⊢
  exact commitsIn_of_follows _ _ hF fun _ _ h => h

end Lvm6.Cert.T24U

namespace Lvm6.CompactB.T24U

open RecursionFast Lvm Lvm.T Lvm.FS Lvm.FST Lvm.X Lvm.Nb Lvm6.X LeanVM.Parameters
open RecursionFast.WitnessSending (decode)
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.XB (HeapHoldsB)
open Lvm6.Cert (schemeBU isBH isB isBH_take)
open Lvm6.Cert.T24U
open scoped NNReal ENNReal

theorem hdrKey6_eq24 (π : Proof) : X.hdrKey6 π = X.hdrKey24 π := by
  unfold X.hdrKey6 X.hdrKey24
  rw [show V.hdrLen Lvm6.V.T24.shV24 = hdrLen P17 from hdrLen24]
  rfl

section Cases

variable (VS : SProg) {inst : V.T24.Inst24} {vk : Digest} {P₂ : List UInt8 → VerifierProgram Bool}
  {ok₂ : Digest → List UInt8 → Bool} (K₀ : KCert (V.T24N.scheme24 inst vk) (Rel (accV VS vk)))
  (KB : KCert (schemeBT24 inst vk P₂ ok₂) (Rel (accV VS vk)))

theorem K3T24_B (x : List UInt8) (h : List Ev) :
    (K3T24 inst vk P₂ ok₂ K₀ KB).B x h = if isBH x then KB.B x h else K₀.B x h := rfl

theorem scheme3T24_P (x : List UInt8) :
    (scheme3T24 inst vk P₂ ok₂).P x = if isBH x then P₂ x else (V.T24N.scheme24 inst vk).P x := rfl

/-- `final_goodT` for the T24 union scheme, with the statement typed as the byte list it is (so no later step
compares the union scheme's statement type with a branch scheme's by unfolding both schemes). -/
theorem final_goodT24 {inst : V.T24.Inst24} {vk : Digest} {P₂ : List UInt8 → VerifierProgram Bool}
    {ok₂ : Digest → List UInt8 → Bool} {R : Digest → Wit → Prop} (K : KCert (scheme3T24 inst vk P₂ ok₂) R)
    (L : Log) (c : Digest) (π : Proof) (hμ : μT (S := scheme3T24 inst vk P₂ ok₂) isBH K L < 1)
    (hacc : (VT (scheme3T24 inst vk P₂ ok₂) isBH c π).runLog L = some true) :
    ∃ (x : List UInt8) (h : List Ev), (scheme3T24 inst vk P₂ ok₂).ok c x = true ∧
      ((scheme3T24 inst vk P₂ ok₂).P x).Reachable h ∧ ((scheme3T24 inst vk P₂ ok₂).P x).after h = some (.ret true) ∧
      ¬ K.B x h ∧ (∀ h', h' <+: h → Boundary h' → ¬ K.B x h') ∧
      (∀ h', h' <+: h → Boundary h' → ¬ (K.cert x).D h') ∧
      ∀ {W' : Type} (f : Digest → List UInt8 → List Ev → W'),
        ExT (scheme3T24 inst vk P₂ ok₂) isBH f c π L = some (f c x h) := by
  have H := final_goodT (S := scheme3T24 inst vk P₂ ok₂) isBH K L c π hμ hacc
  exact H

/-- **The T24 child case** (PR #78's `extA3T` at T24): an accepted non-shape-B proof's extraction. -/
theorem childCaseT24 {i : Hdr → Ty.TyInst6} (hinst : inst = V.T24N.instOfTy24 i)
    (hK₀B : ∀ (x : List UInt8) (h : List Ev), ¬ K₀.B x h → (V.T24N.childStepSpec24 i vk x).D [] h)
    (hK₀ext : ∀ (c : Digest) (x : List UInt8) (h : List Ev), K₀.ext c x h = V.T24N.extractMap24 (V.T24N.iface24 Lvm6.V.T24.P17T24) c x h)
    {L : Log} {c : Digest} {π : Proof} (hS : isS π = true) (hb : isB π = false)
    (hμ : μT (S := scheme3T24 inst vk P₂ ok₂) isBH (K3T24 inst vk P₂ ok₂ K₀ KB) L < 1)
    (hv : (VT (scheme3T24 inst vk P₂ ok₂) isBH c π).runLog L = some true) :
    ∃ w, EXT24 (accV VS) c π L = some w ∧ Rel (accV VS vk) c w := by
  subst hinst
  obtain ⟨x, h, hok, hr, ha, hBd, hBp, hDc, hEx⟩ :=
    final_goodT24 (K3T24 _ vk P₂ ok₂ K₀ KB) L c π hμ hv
  have hR := (K3T24 _ vk P₂ ok₂ K₀ KB).extract hok hr ha hBd hBp hDc
  have hp : (V.T24N.scheme24 (V.T24N.instOfTy24 i) vk).Ex (fun _ x h => (x, h)) c π L = some (x, h) :=
    (Ex3T24_off _ vk P₂ ok₂ (fun (_ : Digest) (x : List UInt8) (h : List Ev) => (x, h)) c π L hb).symm.trans
      (hEx (fun (_ : Digest) (x : List UInt8) (h : List Ev) => (x, h)))
  have hxb : isBH x = false := by
    rw [(X.ex_hdr24 hp).1, isBH_take π _ (by rw [hdrLen24]; simp only [V.hdrLen]; omega)]; exact hb
  have eE : (K3T24 (V.T24N.instOfTy24 i) vk P₂ ok₂ K₀ KB).ext c x h =
      V.T24N.extractMap24 (V.T24N.iface24 Lvm6.V.T24.P17T24) c x h := by
    simp only [K3T24_ext (V.T24N.instOfTy24 i) vk P₂ ok₂ K₀ KB c x h, hxb, Bool.false_eq_true, ↓reduceIte,
      hK₀ext c x h]
  rw [eE] at hR
  by_cases hD : W.InDomW c π L
  · have eP : (scheme3T24 (V.T24N.instOfTy24 i) vk P₂ ok₂).P x = (V.T24N.scheme24 (V.T24N.instOfTy24 i) vk).P x := by
      simp only [@scheme3T24_P (V.T24N.instOfTy24 i) vk P₂ ok₂ x, hxb, Bool.false_eq_true, ↓reduceIte]
    have eB : (K3T24 (V.T24N.instOfTy24 i) vk P₂ ok₂ K₀ KB).B x h = K₀.B x h := by
      simp only [K3T24_B VS K₀ KB x h, hxb, Bool.false_eq_true, ↓reduceIte]
    rw [eP] at hr ha
    rw [eB] at hBd
    have hD₀ := hK₀B x h hBd
    have hG : V.T24N.ExtGood24 i V.T24N.iface24 V.T24N.openingGood24 x h :=
      (V.T24N.childStepSpec24 i vk x).post (VerifierProgram.reach_nil_iff.2 hr) ha hD₀ rfl
    have hBad : ¬ Lvm.FS.Bad L := fun hb' =>
      (muT_lt_one (S := scheme3T24 _ vk P₂ ok₂) isBH hμ).1 (Or.inl hb')
    exact ⟨_, extEqT24_child (accV VS) hS hp hG hD hBad, hR⟩
  · have hk : X.hdrKey6 π = vk := (hdrKey6_eq24 π).trans (X.hdrKey24_of_Ex hp)
    rw [show EXT24 (accV VS) c π L = search (accV VS) (hdrKey6 π) c by
      unfold EXT24; rw [if_pos hS, if_neg hD], hk]
    exact search_spec_acc (fun _ _ hp' => X.sFits_accV hp') ⟨_, hR⟩

end Cases

section CaseB

/-- **The T24 shape-B case** (PR #78's shape-B branch of `certifiedCompactG` at T24), from the replayed raw proof.
Abstracted over the shape-B program `P` and statement check `ok`, as PR #78 does, so Lean never unfolds them. -/
theorem bCaseT24 (VS : SProg) {inst : V.T24.Inst24} {vk : Digest} (Φ : Phases) (Ti : Ty.TInst6)
    (P : List UInt8 → VerifierProgram Bool) (ok : Digest → List UInt8 → Bool)
    (hSIB : ∀ x : List UInt8, Spec (P x) (fun h ↦ h = [])
      (fun b h ↦ b = true → Lvm6.VB.T24H.ExtB (V.T24B.iBfast24 Ti (hdrView P17B x)) h ∧ Lvm6.VB.RGB h)
      ((εI6 : ℝ≥0) : ℝ≥0∞) 0 0)
    (hF : ∀ x, Follows (P x) (opsOf (levsB P17B) (sched6B P17B))) (hQ : Lvm6.VB.QLenAll P)
    (hkey : ∀ (c : Digest) (x : List UInt8), ok c x = true → (hdrView P17B x).vk = vk)
    (K₀ : KCert (V.T24N.scheme24 inst vk) (Rel (accV VS vk))) (KB : KCert (schemeBT24 inst vk P ok) (Rel (accV VS vk)))
    (hKBB : ∀ (x : List UInt8) (h : List Ev), ¬ KB.B x h → (hSIB x).D [] h)
    (hKBext : ∀ (c : Digest) (x : List UInt8) (h : List Ev),
      KB.ext c x h = NodeB.T24H.witOfB24 (hdrView P17B x) (pick6 Whir.IDB h))
    {L : Log} {c : Digest} {π front raw : Proof} (hS : isS π = true) (hπsz : π.size = pzBC)
    (hexp : expandFront π = some front) (hFM : FrontMatches front raw) (hBraw : isB raw = true)
    (hμ : μT (S := scheme3T24 inst vk P ok) isBH (K3T24 inst vk P ok K₀ KB) L < 1)
    (hacc : (VT (schemeBU Φ vk P ok) (fun _ => true) c raw).runLog L = some true) :
    ∃ w, EXT24 (accV VS) c π L = some w ∧ Rel (accV VS vk) c w := by
  have hFC : ∀ x, isBH x = true → CommitsIn (fun ht w => Op.cap ht w ∈ opsOf (levsB P17B) (sched6B P17B)) (P x) :=
    fun x _ => Cert.commitsIn_of_follows _ _ (hF x) fun _ _ h => h
  have hacc3 : (VT (scheme3T24 inst vk P ok) isBH c raw).runLog L = some true := by
    rw [V3T24_on inst vk Φ P ok hFC c raw hBraw]; exact hacc
  obtain ⟨x, h, hok, hr, ha, hBd, hBp, hDc, hEx⟩ := final_goodT24 (K3T24 inst vk P ok K₀ KB) L c raw hμ hacc3
  have hR := (K3T24 inst vk P ok K₀ KB).extract hok hr ha hBd hBp hDc
  have hp : ExT (schemeBU Φ vk P ok) (fun _ => true) (fun _ x h => (x, h)) c raw L = some (x, h) :=
    (Ex3T24_on inst vk Φ P ok hFC (fun (_ : Digest) (x : List UInt8) (h : List Ev) => (x, h)) c raw L
      hBraw).symm.trans (hEx (fun (_ : Digest) (x : List UInt8) (h : List Ev) => (x, h)))
  have hxb : isBH x = true := by
    rw [(ExT_hdrB hp).1, isBH_take raw _ (by simp only [V.hdrLen]; omega)]
    exact hBraw
  have eE : (K3T24 inst vk P ok K₀ KB).ext c x h = NodeB.T24H.witOfB24 (hdrView P17B x) (pick6 Whir.IDB h) := by
    simp only [K3T24_ext inst vk P ok K₀ KB c x h, hxb, ↓reduceIte, hKBext c x h]
  rw [eE] at hR
  by_cases hD : W.InDomW c π L
  · have eP : (scheme3T24 inst vk P ok).P x = P x := by
      simp only [@scheme3T24_P inst vk P ok x, hxb, ↓reduceIte]
    have eB : (K3T24 inst vk P ok K₀ KB).B x h = KB.B x h := by
      simp only [K3T24_B VS K₀ KB x h, hxb, ↓reduceIte]
    rw [eP] at hr ha
    rw [eB] at hBd
    obtain ⟨⟨hpin, -⟩, cl, hma, htie, hgw⟩ :=
      (hSIB x).post (VerifierProgram.reach_nil_iff.2 hr) ha (hKBB x h hBd) rfl
    obtain ⟨hI, hO, hH⟩ := descendsBC Φ vk P ok (hF x) (hQ.q x) hp hπsz hexp hFM hD
      (muT_lt_one (S := scheme3T24 inst vk P ok) isBH hμ).1 hpin hma htie hgw
    have hTape := hdrTapeBC (c := c) (L := L) hπsz hexp hFM (ExT_hdrB hp).1
    exact ⟨_, extEqT24_B (accV VS) (pick6 Whir.IDB h) (hdrView P17B x) hTape hS hπsz hD hI hO hH, hR⟩
  · have hok2 : ok c x = true := (VB.ok_schemeBU Φ vk P ok c x).symm.trans (ExT_ok hp)
    have hkRaw : X.hdrKey6 raw = vk := by
      have hx : x = raw.data.toList.take (hdrLen P17) := (ExT_hdrB hp).1
      rw [X.hdrKey6, ← hx]; exact hkey c x hok2
    have hkPi : X.hdrKey6 π = vk := (hdrKey6_eq_of_front hexp hFM).trans hkRaw
    rw [show EXT24 (accV VS) c π L = search (accV VS) (hdrKey6 π) c by
      unfold EXT24; rw [if_pos hS, if_neg hD], hkPi]
    exact search_spec_acc (fun _ _ hp' => X.sFits_accV hp') ⟨_, hR⟩

end CaseB

end Lvm6.CompactB.T24U
