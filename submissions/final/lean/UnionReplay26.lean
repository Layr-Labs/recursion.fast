import Union26
set_option autoImplicit false
set_option maxRecDepth 145000
set_option maxHeartbeats 4500000
namespace Lvm6.Cert.B26
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.FST Lvm.X LeanVM.Parameters
open RecursionFast.WitnessSending (decode)
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.X (ExtSpec6 pick6 EX6D EX6 G6)
open scoped NNReal ENNReal
open Lvm.Replay Lvm6.V Lvm6.CompactB
theorem V_schemeBU_T_gen (Φ : Phases) (vk : Digest) (prog : List UInt8 → VerifierProgram Bool)
    (ok' : Digest → List UInt8 → Bool) (c : Digest) (π : Proof)
    (hok : ∀ x body, V.hdr6 (toV P17) π = some (x, body) →
      ok' c x = V.hdrOkWithM Cert.magicB leafStmt nodeStmt (toVB _root_.Wide.P17Bwide).nStar vk c ⟨x.toArray⟩) :
    VT (schemeBU Φ vk prog ok') (fun _ => true) c π =
      VT (schemePM Cert.magicB (toVB _root_.Wide.P17Bwide) vk prog) (fun _ => true) c π := by
  unfold VT
  have hh : (schemeBU Φ vk prog ok').hdr π = V.hdr6 (toV P17) π := rfl
  have hh' : (schemePM Cert.magicB (toVB _root_.Wide.P17Bwide) vk prog).hdr π = V.hdr6 (toV P17) π := rfl
  rw [hh, hh']
  rcases e : V.hdr6 (toV P17) π with _ | ⟨x, body⟩
  · rfl
  · dsimp only
    have hpre : (schemeBU Φ vk prog ok').preOk c x =
        (schemePM Cert.magicB (toVB _root_.Wide.P17Bwide) vk prog).preOk c x := by
      show (ok' c x && _) = (V.hdrOkWithM Cert.magicB leafStmt nodeStmt (toVB _root_.Wide.P17Bwide).nStar vk c ⟨x.toArray⟩ && _)
      rw [hok x body e]; rfl
    rw [hpre]
    split
    · refine congrArg (OProg.query _) (funext fun a₀ => congrArg (OProg.query _) (funext fun st => ?_))
      erw [Scheme.atS_eq (schemePM Cert.magicB (toVB _root_.Wide.P17Bwide) vk prog) rfl]
      have hrw : ((schemeBU Φ vk prog ok').atS x).rw =
          (schemePM Cert.magicB (toVB _root_.Wide.P17Bwide) vk prog).rw := by
        funext n
        show max 1 (V.rwOf (sched6B _root_.Wide.P17Bwide) n) = V.rwOf (sched6B _root_.Wide.P17Bwide) n
        exact Nat.max_eq_right (V.rwOf_pos _ n)
      exact runWT_congr true hrw rfl rfl rfl rfl rfl (prog x) 0 st [] [] body
    · rfl

theorem V_schemeBU_T_eq (Φ : Phases) (vk : Digest) (hcap : PhBTab.capInB = true) (c : Digest) (π : Proof)
    (hb : (Lvm.u64At π 8 == 1) = true) :
    VT (schemeBU Φ vk Lvm6.Subfield32.Snd.B26.P₂ (Lvm6.VB.ok₂ vk)) (fun _ => true) c π =
      VT (schemePM Cert.magicB (toVB _root_.Wide.P17Bwide) vk Lvm6.Subfield32.Snd.B26.P₂) (fun _ => true) c π := by
  refine V_schemeBU_T_gen Φ vk Lvm6.Subfield32.Snd.B26.P₂ (Lvm6.VB.ok₂ vk) c π fun x body e => ?_
  have hb' : Lvm.u64At ⟨x.toArray⟩ 8 = Lvm.u64At π 8 := by rw [Lvm6.Cert.hdr6_some e, Lvm6.VB.u64At_take]
  unfold Lvm6.VB.ok₂
  rw [hcap, hb', hb, Bool.true_and, Bool.true_and]; rfl
theorem V3T_on (Φ : Phases) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool) (ok₂ : Digest → List UInt8 → Bool)
    (hFB : ∀ x, isBH x = true → CommitsIn (fun ht w => Op.cap ht w ∈ opsOf (levsB _root_.Wide.P17Bwide) (sched6B _root_.Wide.P17Bwide)) (P₂ x))
    (c : Digest) (π : Proof) (hb : isB π = true) :
    VT (scheme3 Φ vk P₂ ok₂) isBH c π = VT (schemeBU Φ vk P₂ ok₂) (fun _ => true) c π := by
  unfold VT
  have hh3 : (scheme3 Φ vk P₂ ok₂).hdr π = (schemeU1 Φ vk).hdr π := rfl
  have hhB : (schemeBU Φ vk P₂ ok₂).hdr π = (schemeU1 Φ vk).hdr π := rfl
  rw [hh3, hhB]
  rcases e : (schemeU1 Φ vk).hdr π with _ | ⟨x, body⟩
  · rfl
  · obtain ⟨hxb, K, hC, hA⟩ := agreeOn Φ vk P₂ ok₂ hFB π hb x body e
    dsimp only
    have hP : (scheme3 Φ vk P₂ ok₂).P x = P₂ x := by show (if isBH x = true then P₂ x else _) = _; rw [hxb]; rfl
    have hok : (scheme3 Φ vk P₂ ok₂).preOk c x = (schemeBU Φ vk P₂ ok₂).preOk c x := by
      show ((if isBH x = true then ok₂ c x else _) && _) = _; rw [hxb]; rfl
    rw [hxb, hok, hP]
    split
    · refine congrArg (OProg.query _) (funext fun a₀ => congrArg (OProg.query _) (funext fun st => ?_))
      exact runWT_agreeOn hA true (P₂ x) hC 0 st [] [] body (by simp)
    · rfl

theorem Ex3T_on (Φ : Phases) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool) (ok₂ : Digest → List UInt8 → Bool)
    (hFB : ∀ x, isBH x = true → CommitsIn (fun ht w => Op.cap ht w ∈ opsOf (levsB _root_.Wide.P17Bwide) (sched6B _root_.Wide.P17Bwide)) (P₂ x))
    {W' : Type} (ext : Digest → List UInt8 → List Ev → W') (c : Digest) (π : Proof) (L : Log) (hb : isB π = true) :
    ExT (scheme3 Φ vk P₂ ok₂) isBH ext c π L = ExT (schemeBU Φ vk P₂ ok₂) (fun _ => true) ext c π L := by
  unfold ExT
  have hh3 : (scheme3 Φ vk P₂ ok₂).hdr π = (schemeU1 Φ vk).hdr π := rfl
  have hhB : (schemeBU Φ vk P₂ ok₂).hdr π = (schemeU1 Φ vk).hdr π := rfl
  rw [hh3, hhB]
  rcases e : (schemeU1 Φ vk).hdr π with _ | ⟨x, body⟩
  · rfl
  · obtain ⟨hxb, K, hC, hA⟩ := agreeOn Φ vk P₂ ok₂ hFB π hb x body e
    dsimp only
    have hP : (scheme3 Φ vk P₂ ok₂).P x = P₂ x := by show (if isBH x = true then P₂ x else _) = _; rw [hxb]; rfl
    have hok : (scheme3 Φ vk P₂ ok₂).preOk c x = (schemeBU Φ vk P₂ ok₂).preOk c x := by
      show ((if isBH x = true then ok₂ c x else _) && _) = _; rw [hxb]; rfl
    rw [hxb, hok, hP]
    split
    · congr 1; funext e₀; congr 1; funext e₁
      have htr := trunT_agreeOn hA true L (P₂ x) hC e₁.2 [] [] body [] (by simp)
      change (trunT ((scheme3 Φ vk P₂ ok₂).atS x) true L (P₂ x) e₁.2 [] [] body []).bind _ =
        (trunT ((schemeBU Φ vk P₂ ok₂).atS x) true L (P₂ x) e₁.2 [] [] body []).bind _
      rw [htr]
    · rfl

theorem V3T_off (Φ : Phases) (hF17 : PhasesFollow Φ P17) (vk : Digest)
    (P₂ : List UInt8 → VerifierProgram Bool) (ok₂ : Digest → List UInt8 → Bool)
    (c : Digest) (π : Proof) (hb : isB π = false) (hf : V.isF π = false) :
    VT (scheme3 Φ vk P₂ ok₂) isBH c π = (schemeU Φ vk).V c π := by
  rw [VT_eq_V_of_false (S := scheme3 Φ vk P₂ ok₂) isBH fun x body e => (agreeOff Φ hF17 vk P₂ ok₂ π hb hf x body e).1]
  exact V3_off Φ hF17 vk P₂ ok₂ c π hb hf

theorem Ex3T_off (Φ : Phases) (hF17 : PhasesFollow Φ P17) (vk : Digest)
    (P₂ : List UInt8 → VerifierProgram Bool) (ok₂ : Digest → List UInt8 → Bool)
    {W' : Type} (ext : Digest → List UInt8 → List Ev → W') (c : Digest) (π : Proof) (L : Log)
    (hb : isB π = false) (hf : V.isF π = false) :
    ExT (scheme3 Φ vk P₂ ok₂) isBH ext c π L = (schemeU Φ vk).Ex ext c π L := by
  rw [ExT_eq_Ex_of_false (S := scheme3 Φ vk P₂ ok₂) isBH ext fun x body e => (agreeOff Φ hF17 vk P₂ ok₂ π hb hf x body e).1]
  exact Ex3_off Φ hF17 vk P₂ ok₂ ext c π L hb hf

theorem ExT_hdrB {Φ : Phases} {vk : Digest} {P₂ : List UInt8 → VerifierProgram Bool}
    {ok₂ : Digest → List UInt8 → Bool} {c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hE : ExT (schemeBU Φ vk P₂ ok₂) (fun _ => true) (fun _ x h => (x, h)) c π L = some (x, h)) :
    x = π.data.toList.take (V.hdrLen (toV P17)) ∧ V.hdrLen (toV P17) ≤ π.size := by
  unfold ExT at hE
  have hh : (schemeBU Φ vk P₂ ok₂).hdr π = V.hdr6 (toV P17) π := rfl
  rw [hh] at hE
  by_cases hs : V.hdrLen (toV P17) ≤ π.size
  · rw [V.hdr6, if_pos hs] at hE
    dsimp only at hE
    split at hE
    · obtain ⟨_, _, hE⟩ := Option.bind_eq_some_iff.mp hE
      obtain ⟨_, _, hE⟩ := Option.bind_eq_some_iff.mp hE
      obtain ⟨⟨b, _⟩, _, hE⟩ := Option.bind_eq_some_iff.mp hE
      split at hE
      · exact ⟨(Prod.mk.inj (Option.some.inj hE)).1.symm, hs⟩
      · cases hE
    · cases hE
  · rw [V.hdr6, if_neg hs] at hE; cases hE

end Lvm6.Cert.B26
