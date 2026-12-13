import Recursive26
import Lower26
import Witness26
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

theorem lower_eq (c : Digest) (π : Proof) (L : Log) (hs : π.size = pz6) (hD : W.InDomW c π L) :
    _root_.Wide.Front.extract c π L = Eden mem17 mpwX (extIR6 DD) c π L := by
  rw [_root_.Wide.Front.extract, if_pos hD, _root_.Wide.Front.fullIR, show (2 : ℕ)^35 = mem17 from rfl, Eden, Eden, den, den]
  have hreg : regs ≤ mem17 := by simp only [regs, mem17]; norm_num
  have hInv := inv_initSt (Nat.le_trans hreg (Nat.le_add_right mem17 (mpwX * (extractorInput c π L).length)))
  have h6 : (extractorInput c π L).toArray.getD 4 0 = BitVec.ofNat 64 pz6 := by
        rw [getD_toArray, tape_getD4, hs]; rfl
  have hneG : (extractorInput c π L).toArray.getD 4 0 ≠ BitVec.ofNat 64 pzG := by
        rw [getD_toArray, tape_getD4, hs]; decide
  rw [o_extIRU3C DD (.blk []) _root_.Wide.Front.dec _ _ hInv (fun _ => Or.inl h6), o_extIRU DD (.blk []) _ _ hInv (fun _ => hneG)]

theorem lower_out (c : Digest) (π : Proof) (L : Log) (hs : π.size = pz6)
    (hS : isS π = true) (hD : ¬ W.InDomW c π L) :
    _root_.Wide.Front.extract c π L = search (accV _root_.Wide.Front.vs) (X.hdrKey6 π) c := by
  rw [_root_.Wide.Front.extract, if_neg hD, if_pos hS, _root_.Wide.Front.hdrKeyWide, if_neg (by rw [hs]; decide +kernel)]
theorem extA3T (hB : V.staticOk6 V.base6 = true) (P : List UInt8 → VerifierProgram Bool)
    (vk : Digest) (KB : KCert (schemeBU (ΦU hB) vk P (ok₂ vk)) (Rel (accV (VScU3 VSBcompactRawwide) vk)))
    (L : Log) (c : Digest) (π : Proof) (hS : isS π = true) (hb : isB π = false) (hf : V.isF π = false)
    (hμ : μT isBH (K3 hB VSBcompactRawwide P (ok₂ vk) vk KB) L < 1)
    (hacc3 : (VT (scheme3 (ΦU hB) vk P (ok₂ vk)) isBH c π).runLog L = some true) :
    (∃ w, _root_.Wide.Front.extract c π L = some w ∧ Rel (accV (VScU3 VSBcompactRawwide) vk) c w) ∨
      _root_.Wide.Front.extract c π L = ExT (scheme3 (ΦU hB) vk P (ok₂ vk)) isBH (K3 hB VSBcompactRawwide P (ok₂ vk) vk KB).ext c π L := by
  have hacc : ((schemeU (ΦU hB) vk).V c π).runLog L = some true := by
    rwa [V3T_off (ΦU hB) (V.phasesFollowWU17 _) vk P (ok₂ vk) c π hb hf] at hacc3
  have hlen : π.size = X.pz6 :=
    len6_whirAt (V.phasesFollow6 V.base6 hB) (V.Φ6_whir V.base6 hB) vk c π L hS (accA hB vk L c π hf hacc)
  obtain ⟨w, hw, hR⟩ := final_lawT (S := scheme3 (ΦU hB) vk P (ok₂ vk)) isBH (K3 hB VSBcompactRawwide P (ok₂ vk) vk KB) L c π hμ hacc3
  have hw' := hw
  rw [Lvm6.CompactB.ExT_map (S := scheme3 (ΦU hB) vk P (ok₂ vk)) (isTrunc := isBH)] at hw'
  obtain ⟨⟨x, h⟩, hp3, rfl⟩ := Option.map_eq_some_iff.mp hw'
  have hp : (schemeU (ΦU hB) vk).Ex (fun _ x h => (x, h)) c π L = some (x, h) :=
    (Ex3T_off (ΦU hB) (V.phasesFollowWU17 _) vk P (ok₂ vk)
      (fun (_ : Digest) (x : List UInt8) (h : List Ev) => (x, h)) c π L hb hf).symm.trans hp3
  have hpA : (schemeOf (prog6 (V.Φ6 V.base6 hB)) P17 vk).Ex (fun _ x h => (x, h)) c π L = some (x, h) :=
    (exA hB vk c π hf L).symm.trans hp
  have hxb : isBH x = false := by rw [(Ex_hdrU hp).1, isBH_take π 824 (by norm_num)]; exact hb
  by_cases hD : W.InDomW c π L
  · right
    rw [lower_eq c π L hlen hD, hw]
    have hx : shOf x = P17 := by rw [(Ex_hdrU hp).1, shOf_take, hf]; rfl
    have hG := G6_of_ExtU hB hx (ext_of_avail3T hB P vk KB hb hf hμ hacc3 hp)
    have hFull : ¬ Lvm.FS.Bad L := fun hb' =>
      (muT_lt_one (S := scheme3 (ΦU hB) vk P (ok₂ vk)) isBH hμ).1 (Or.inl hb')
    obtain ⟨hI, hO, hH⟩ := descendsD_memB (V.phasesFollow6 V.base6 hB) (V.Φ6_whir V.base6 hB) hpA hlen hD.2.1 hD.2.2
      hFull hG
    rw [ex6_some_memB (Whir.I6 P17) hS hlen hpA hI hO hH, K3_ext_off hB VSBcompactRawwide P (ok₂ vk) vk KB c x h hxb]
    show some (ExtSpec6 (Whir.I6 P17) c x h) = some (ExtSpec6 (Whir.I6U (shOf x)) c x h)
    rw [hx, Whir.I6U_key openKey_P17, X.I6_P]
  · left
    have hk : X.hdrKey6 π = vk := hdrKey6_of_ExU hp
    rw [lower_out c π L hlen hS hD, hk]
    exact search_spec_acc (fun _ _ hp' => X.sFits_accV hp') ⟨_, hR⟩

end Lvm6.Cert.B26
