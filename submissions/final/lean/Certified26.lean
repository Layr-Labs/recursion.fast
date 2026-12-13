import RecursiveBase26
import FinishReader26
import WireUnion26
import Output26
set_option autoImplicit false
set_option maxRecDepth 145000
set_option maxHeartbeats 4500000
namespace Lvm6.Cert.B26
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.FST Lvm.X LeanVM.Parameters
open RecursionFast.WitnessSending (decode)
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.X (ExtSpec6 pick6 EX6D EX6 G6)
open scoped NNReal ENNReal
open Lvm6.CompactB
open Lvm6.X Lvm6.FD Lvm.Nb
open Multiproof.TruncatedMerkle (logicalAnswer ledger_slack)
open Lvm6.XB (witOfB HeapHoldsB)
open Lvm6.Subfield32.Snd.B26 (P₂ SIB followsP₂ qlenAll_P₂)
open Lvm6.VB (ok₂ hdrB_of_ok hngOf)
open _root_.Wide
open _root_.Wide.Front
theorem secureGeneric (P : List UInt8 → VerifierProgram Bool)
    (hSIB : ∀ hB : V.staticOk6 V.base6 = true, ∀ x,
      Spec (P x) (fun h ↦ h = []) (fun b h ↦ b = true → Lvm6.Subfield32.Snd.B26.ExtB (V.iBdep (hdrView _root_.Wide.P17Bwide x)) h ∧ Lvm6.Subfield32.Snd.B26.RGB h)
        ((εI6 : ℝ≥0) : ℝ≥0∞) 0 0)
    (hF : ∀ x, Follows (P x) (opsOf (levsB _root_.Wide.P17Bwide) (sched6B _root_.Wide.P17Bwide)))
    (hQ : Lvm6.Subfield32.Snd.B26.QLenAll P)
    (hRepT : ∀ (hB : V.staticOk6 V.base6 = true) vk L c π,
      (VSBcompactRawwide vk c π).runLog L = some true →
      π.size ∈ sizesBCwide ∧
        ∃ front raw : Proof,
          expandFront π = some front ∧
          isS raw = true ∧ Cert.isB raw = true ∧ raw.size = Lvm6.CompactB.B26.wideRawBytes ∧
          Lvm6.CompactB.B26.FrontMatches front raw ∧
          (VT (schemeBU (ΦU hB) vk P (ok₂ vk)) (fun _ => true) c raw).runLog L = some true) :

    SecureWide := by
  apply open_case.mpr
  intro hg
  unfold SecureWide
  rw [candidate_eq]
  intro vk
  set EX := _root_.Wide.Front.extract
  set extX := _root_.Wide.Front.extractor
  have hq : ∀ H vk c π, isS π = true → ((VScU3 VSBcompactRawwide vk c π).queries H).length ≤ qVlvm :=
    fun H vk c π _ => _root_.Wide.Queries.full_bound H vk c π
  have hEW : ∀ c π L, isS π = false → EX c π L = decode π := _root_.Wide.Front.witness
  set KBc := KBcompactG P (hSIB hg) hF hg vk
  set K := K3 hg VSBcompactRawwide P (ok₂ vk) vk KBc
  have hε : εFST K ≤ (2 : ℝ≥0)⁻¹ ^ 128 := by
    have he1 : K.ε = 0 := by
      show max (K1 hg VSBcompactRawwide vk).ε KBc.ε = 0
      have e1 : (K1 hg VSBcompactRawwide vk).ε = 0 := rfl
      have e2 : KBc.ε = 0 := rfl
      rw [e1, e2, max_self]
    have he2 : K.εB = 7 * (2 : ℝ≥0)⁻¹ ^ 131 := by
      show max (K1 hg VSBcompactRawwide vk).εB KBc.εB = _
      have e1 : (K1 hg VSBcompactRawwide vk).εB = εI6 + 0 := rfl
      have e2 : KBc.εB = εI6 + 0 := rfl
      rw [e1, e2, max_self, add_zero]
    unfold εFST
    rw [he1, zero_add, he2]
    exact ledger_slack
  have hFC : ∀ x, isBH x = true →
      CommitsIn (fun ht w => Op.cap ht w ∈ opsOf (levsB _root_.Wide.P17Bwide) (sched6B _root_.Wide.P17Bwide)) (P x) :=
    fun x _ => commitsIn_of_follows _ _ (hF x) fun _ _ h => h
  change KS (Rel ((submissionOf (VScU3 VSBcompactRawwide) EX extX).acc vk))
    ((submissionOf (VScU3 VSBcompactRawwide) EX extX).V vk) (submissionOf (VScU3 VSBcompactRawwide) EX extX).E
    (submissionOf (VScU3 VSBcompactRawwide) EX extX).ε (submissionOf (VScU3 VSBcompactRawwide) EX extX).qV
  rw [submissionOf_acc, submissionOf_ε]
  have k := (KState.congr (kstate_of_kcertT (S := scheme3 (ΦU hg) vk P (ok₂ vk)) isBH K) (V' := Vwith (VScU3 VSBcompactRawwide) vk) (E' := EX) (by
    intro L c π hl hμ hacc
    have hμ' : μT (S := scheme3 (ΦU hg) vk P (ok₂ vk)) isBH K L < 1 :=
      (muT_le_adjusted (S := scheme3 (ΦU hg) vk P (ok₂ vk)) isBH K L).trans_lt hμ
    cases hS : isS π
    · left
      obtain ⟨w, hw, hR⟩ := V_W_runLog (VScU3 VSBcompactRawwide) vk c π hS hacc
      exact ⟨w, by rw [hEW c π L hS, hw], hR⟩
    · rw [V_S (VScU3 VSBcompactRawwide) vk c π hS] at hacc
      cases hb : isB π
      · rw [VScU3_not_isB VSBcompactRawwide vk c π hb] at hacc
        cases hf : V.isF π
        · have hv : (VT (scheme3 (ΦU hg) vk P (ok₂ vk)) isBH c π).runLog L = some true := by
            rw [V3T_off (ΦU hg) (V.phasesFollowWU17 _) vk P (ok₂ vk) c π hb hf]
            exact refA hg vk L c π hS hf (by rw [VScU_not_isF vk c π hf]; exact hacc)
          rcases extA3T hg P vk KBc L c π hS hb hf hμ' hv with hw | he
          · exact .inl hw
          · exact .inr ⟨hv, he⟩
        · rw [VSc6_isF vk c π hf] at hacc
          cases L <;> simp [OProg.runLog] at hacc
      · left
        rw [VScU3_isB VSBcompactRawwide vk c π hb] at hacc
        obtain ⟨hπsz, front, raw, hexp, hSraw, hBraw, hrawSz, hFM, haccBU⟩ := hRepT hg vk L c π hacc
        have hacc3 : (VT (scheme3 (ΦU hg) vk P (ok₂ vk)) isBH c raw).runLog L = some true := by
          rwa [V3T_on (ΦU hg) vk P (ok₂ vk) hFC c raw hBraw]
        obtain ⟨w, hw, hR⟩ := final_lawT (S := scheme3 (ΦU hg) vk P (ok₂ vk)) isBH K L c raw hμ' hacc3
        have hw' := hw
        rw [Lvm6.CompactB.ExT_map (S := scheme3 (ΦU hg) vk P (ok₂ vk)) (isTrunc := isBH)] at hw'
        obtain ⟨⟨x, h⟩, hp3, rfl⟩ := Option.map_eq_some_iff.mp hw'
        have hp : ExT (schemeBU (ΦU hg) vk P (ok₂ vk)) (fun _ => true) (fun _ x h => (x, h)) c raw L = some (x, h) :=
          (Ex3T_on (ΦU hg) vk P (ok₂ vk) hFC (fun (_ : Digest) (x : List UInt8) (h : List Ev) => (x, h)) c raw L hBraw).symm.trans hp3
        have hxb : isBH x = true := by
          rw [(ExT_hdrB hp).1, isBH_take raw _ (by simp only [V.hdrLen]; omega)]
          exact hBraw
        have hK3 : K.ext c x h = witOfB (hdrView _root_.Wide.P17Bwide x) (pick6 Lvm6.Subfield32.Deployed.B26.IDB h) := by
          have e := UB.kcert3_ext (S₀ := Cert.schemeU1 (ΦU hg) vk) (p := isBH) (P₂ := P) (ok₂ := ok₂ vk)
            (c₃ := V.capOfL levs3) (o₃ := V.occL levs3) (r₃ := r3 (ΦU hg) vk)
            (cB := V.capOfL (levsB _root_.Wide.P17Bwide)) (oB := V.occL (levsB _root_.Wide.P17Bwide))
            (rB := fun _ => some (V.rwOf (sched6B _root_.Wide.P17Bwide))) (K1 hg VSBcompactRawwide vk) KBc c x h
          simp only [hxb, ↓reduceIte] at e
          exact e
        by_cases hD : W.InDomW c π L
        · obtain ⟨hpin, cl, hma, htie, hgw⟩ :=
            ext_of_avail_compactGT P (hSIB hg) hF hg vk L c raw x h hBraw hμ' hacc3 hp
          obtain ⟨hI, hO, hH⟩ := _root_.Wide.Front.descendsBC (ΦU hg) vk P (ok₂ vk) (hF x) (hQ.q x) hp
            hπsz hexp hFM hD (muT_lt_one (S := scheme3 (ΦU hg) vk P (ok₂ vk)) isBH hμ').1 hpin hma htie hgw
          have hTape := _root_.Wide.Front.hdrTapeBC (c := c) (L := L) (sizesBCwide_ok _ hπsz).1 hexp hFM (ExT_hdrB hp).1
          have hEq := _root_.Wide.Front.extEqBC_tape
            (pick6 Lvm6.Subfield32.Deployed.B26.IDB h) (hdrView _root_.Wide.P17Bwide x) hTape hS hπsz hD hI hO hH
          rw [hK3] at hR
          exact ⟨witOfB (hdrView _root_.Wide.P17Bwide x) (pick6 Lvm6.Subfield32.Deployed.B26.IDB h), hEq, hR⟩
        · have hok : ok₂ vk c x = true :=
            (ok_schemeBU (ΦU hg) vk P (ok₂ vk) c x).symm.trans (ExT_ok hp)
          have hkey : (hdrView P17 x).vk = vk := (hdrB_of_ok hok).2.2.2.1
          have hkRaw : X.hdrKey6 raw = vk := by
            have hx : x = raw.data.toList.take (hdrLen P17) := (ExT_hdrB hp).1
            rw [X.hdrKey6, ← hx]; exact hkey
          have hkPi : hdrKeyWide π = vk := (_root_.Wide.Front.hdrKeyWide_eq_of_front hπsz hexp hFM).trans hkRaw
          change ∃ w, EX c π L = some w ∧ Rel (accV (VScU3 VSBcompactRawwide) vk) c w
          rw [show EX c π L = search (accV (VScU3 VSBcompactRawwide)) (hdrKeyWide π) c by
            unfold EX _root_.Wide.Front.extract; rw [if_neg hD, if_pos hS]; rfl, hkPi]
          exact search_spec_acc (fun _ _ hp' => X.sFits_accV hp') ⟨_, hR⟩)).mono hε
  exact k.ks fun H c π => V_queries_le (VScU3 VSBcompactRawwide) H (hq H) vk c π

theorem secure : SecureWide :=
  secureGeneric P₂ SIB followsP₂ qlenAll_P₂
    (fun hB vk L c π => Lvm6.CompactB.B26.VSBcompact_union (ΦU hB) L vk c π)

theorem certifiedWide : CertificateR XB.declared6B _root_.Wide.Front.candidate :=
  certificate_iff.mpr secure

end Lvm6.Cert.B26
