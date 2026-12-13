import UnionReplay26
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
theorem extractB_compact (hB : V.staticOk6 V.base6 = true) (vk : Digest) {c : Digest} {x : List UInt8} {h : List Ev}
    (hok : ok₂ vk c x = true) (hE : Lvm6.Subfield32.Snd.B26.ExtB (V.iBdep (hdrView _root_.Wide.P17Bwide x)) h) :
    Rel (accV (VScU3 VSBcompactRawwide) vk) c (witOfB (hdrView _root_.Wide.P17Bwide x) (pick6 Lvm6.Subfield32.Deployed.B26.IDB h)) := by
  obtain ⟨hp, q, hq, pB, hlen, hS, ⟨_hτ, hTG⟩, hA⟩ := hE
  obtain ⟨hcap, hb, hc, hvk, hx⟩ := hdrB_of_ok hok
  have hpick : pick6 Lvm6.Subfield32.Deployed.B26.IDB h = q := Cert.pick6_eq (I := Lvm6.Subfield32.Deployed.B26.IDBc) hp hq
  rw [hpick]
  exact NodeB.nodeB hB hcap VSBcompactRawwide vk c (hdrView _root_.Wide.P17Bwide x) q hc hvk hb hx ⟨pB, hlen, hS, hTG, hA⟩

set_option maxRecDepth 125000 in

noncomputable def KBcompactG (P : List UInt8 → VerifierProgram Bool)
    (SI : ∀ x, Spec (P x) (fun h ↦ h = []) (fun b h ↦ b = true → Lvm6.Subfield32.Snd.B26.ExtB (V.iBdep (hdrView _root_.Wide.P17Bwide x)) h ∧ Lvm6.Subfield32.Snd.B26.RGB h)
      ((εI6 : ℝ≥0) : ℝ≥0∞) 0 0)
    (hF : ∀ x, Follows (P x) (opsOf (levsB _root_.Wide.P17Bwide) (sched6B _root_.Wide.P17Bwide))) (hB : V.staticOk6 V.base6 = true) (vk : Digest) :
    KCert (schemeBU (ΦU hB) vk P (ok₂ vk)) (Rel (accV (VScU3 VSBcompactRawwide) vk)) :=
  kcertOfInv (S := schemeBU (ΦU hB) vk P (ok₂ vk)) (εI := εI6) (εL := 0)
    (Ext := fun x h ↦ Lvm6.Subfield32.Snd.B26.ExtB (V.iBdep (hdrView _root_.Wide.P17Bwide x)) h ∧ Lvm6.Subfield32.Snd.B26.RGB h)
    SI zero_le_εI6 (hngOf P fun x ↦ @Follows.noGrind Bool (P x) _ (hF x))
    (fun _ _ ↦ False) (fun _ ↦ not_false) (fun _ _ _ _ ↦ not_false) (fun _ _ _ _ _ ↦ not_false)
    (fun _ _ _ _ _ ↦ by rw [esc_of_forall (fun _ => not_false)]; exact zero_le)
    ((add_zero εI6).trans_lt εI6_lt_one)
    (fun _ (x : List UInt8) h ↦ witOfB (hdrView _root_.Wide.P17Bwide x) (pick6 Lvm6.Subfield32.Deployed.B26.IDB h))
    (fun {c x _} hok _ _ hE _ _ ↦ extractB_compact hB vk ((ok_schemeBU (ΦU hB) vk P (ok₂ vk) c x).symm.trans hok)
      (And.left hE))

theorem ext_of_avail_compactGT (P : List UInt8 → VerifierProgram Bool)
    (SI : ∀ x, Spec (P x) (fun h ↦ h = []) (fun b h ↦ b = true → Lvm6.Subfield32.Snd.B26.ExtB (V.iBdep (hdrView _root_.Wide.P17Bwide x)) h ∧ Lvm6.Subfield32.Snd.B26.RGB h)
      ((εI6 : ℝ≥0) : ℝ≥0∞) 0 0)
    (hF : ∀ x, Follows (P x) (opsOf (levsB _root_.Wide.P17Bwide) (sched6B _root_.Wide.P17Bwide)))
    (hB : V.staticOk6 V.base6 = true) (vk : Digest)
    (L : Log) (c : Digest) (raw : Proof) (x : List UInt8) (h : List Ev) (hb : isB raw = true)
    (hμ : μT isBH (K3 hB VSBcompactRawwide P (ok₂ vk) vk (KBcompactG P SI hF hB vk)) L < 1)
    (hacc : (VT (scheme3 (ΦU hB) vk P (ok₂ vk)) isBH c raw).runLog L = some true)
    (hE : ExT (schemeBU (ΦU hB) vk P (ok₂ vk)) (fun _ => true) (fun _ x h => (x, h)) c raw L = some (x, h)) :
    Lvm6.Subfield32.Deployed.B26.IDB.pinned h ∧ ∃ cl : StackClaim6, cl.Multiaffine 23 ∧
      (∀ q ∈ Lvm6.Subfield32.Deployed.B26.IDB.ball h, cl.Holds 23 q → q ∈ Lvm6.Subfield32.Deployed.B26.IDB.cands h) ∧ Lvm6.Subfield32.Deployed.B26.GWB cl h := by
  obtain ⟨x', h', -, hr, ha, hBd, -, -, hEx⟩ :=
    final_goodT (S := scheme3 (ΦU hB) vk P (ok₂ vk)) isBH _ L c raw hμ hacc
  have hFB : ∀ x, isBH x = true →
      CommitsIn (fun ht w => Op.cap ht w ∈ opsOf (levsB _root_.Wide.P17Bwide) (sched6B _root_.Wide.P17Bwide)) (P x) :=
    fun x _ => commitsIn_of_follows _ _ (hF x) fun _ _ h => h
  have hE3 := (Ex3T_on (ΦU hB) vk P (ok₂ vk) hFB
    (fun (_ : Digest) (x : List UInt8) (h : List Ev) => (x, h)) c raw L hb).symm.trans
    (hEx (fun (_ : Digest) (x : List UInt8) (h : List Ev) => (x, h)))
  have hE4 := hE.symm.trans hE3
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hE4)
  have hxb : isBH x = true := by
    rw [(ExT_hdrB hE).1, isBH_take raw _ (by decide)]; exact hb
  change (if isBH x = true then P x else _).Reachable h at hr
  change (if isBH x = true then P x else _).after h = some (.ret true) at ha
  change ¬ (if isBH x = true then (KBcompactG P SI hF hB vk).B x h else _) at hBd
  rw [hxb] at hr ha hBd
  simp only [↓reduceIte] at hr ha hBd
  have hD : (SI x).D [] h := by
    by_contra hD
    exact hBd (Or.inl hD)
  obtain ⟨⟨hp, -⟩, hrg⟩ := (SI x).post (VerifierProgram.reach_nil_iff.2 hr) ha hD rfl
  exact ⟨hp, hrg⟩

theorem ext_of_avail3T (hB : V.staticOk6 V.base6 = true) (P : List UInt8 → VerifierProgram Bool)
    (vk : Digest) (KB : KCert (schemeBU (ΦU hB) vk P (ok₂ vk)) (Rel (accV (VScU3 VSBcompactRawwide) vk)))
    {c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List Ev} (hb : isB π = false) (hf : V.isF π = false)
    (hμ : μT isBH (K3 hB VSBcompactRawwide P (ok₂ vk) vk KB) L < 1)
    (hacc : (VT (scheme3 (ΦU hB) vk P (ok₂ vk)) isBH c π).runLog L = some true)
    (hE : (schemeU (ΦU hB) vk).Ex (fun _ x h ↦ (x, h)) c π L = some (x, h)) :
    ExtU Whir.I6U (fun _ q => SP.SGood6 q) (fun x q => Ty.TGood6 (V.inst6 V.base6 hB x) q) Whir.GWDcU x h := by
  obtain ⟨x', h', -, hr, ha, hBd, -, -, hEx⟩ :=
    final_goodT (S := scheme3 (ΦU hB) vk P (ok₂ vk)) isBH _ L c π hμ hacc
  have hE3 := (Ex3T_off (ΦU hB) (V.phasesFollowWU17 _) vk P (ok₂ vk)
    (fun (_ : Digest) (x : List UInt8) (h : List Ev) => (x, h)) c π L hb hf).symm.trans
    (hEx (fun (_ : Digest) (x : List UInt8) (h : List Ev) => (x, h)))
  have hE4 := hE.symm.trans hE3
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hE4)
  have hxb : isBH x = false := by rw [(Ex_hdrU hE).1, isBH_take π 824 (by norm_num)]; exact hb
  change (if isBH x = true then _ else ((schemeU (ΦU hB) vk).P x)).Reachable h at hr
  change (if isBH x = true then _ else ((schemeU (ΦU hB) vk).P x)).after h = some (.ret true) at ha
  change ¬ (if isBH x = true then KB.B x h else (K1 hB VSBcompactRawwide vk).B x h) at hBd
  rw [hxb] at hr ha hBd
  simp only [Bool.false_eq_true, ↓reduceIte] at hr ha hBd
  rw [K1_B] at hBd
  have hD : (SIU (V.phaseSpecsWU (V.inst6 V.base6 hB)) (V.openGoodWU (V.inst6 V.base6 hB)) vk x).D [] h := by
    by_contra hD
    exact hBd (Or.inl hD)
  exact (SIU (V.phaseSpecsWU (V.inst6 V.base6 hB)) (V.openGoodWU (V.inst6 V.base6 hB)) vk x).post
    (VerifierProgram.reach_nil_iff.2 hr) ha hD rfl

end Lvm6.Cert.B26
