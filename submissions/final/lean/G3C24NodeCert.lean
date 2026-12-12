import G3C24NodeDecision

set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 700000

namespace Lvm6.Node.T24

open RecursionFast Lvm Lvm.FS Lvm.Replay Lvm.T Lvm.Typed Lvm.QSig Lvm.QLink Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har
open LeanVM.Parameters
open Lvm6.Q Lvm6.QK Lvm6.QD Lvm6.Node.Dep Lvm6.Node.Asm Lvm6.Node.Split24 Lvm6.Ty
open Lvm6.V.T24 (shV24)
open Lvm6.V.T24N

attribute [local irreducible] P6T24 progMbT24 Cert.trace24

section Deployed

variable (lay : Lay) (P : V.PT) (h : staticOkT24 (tiOfLM24 lay (progMbT24 lay)) P = true)
local notation "Circuit" => (tiOfLM24 lay (progMbT24 lay))
local notation "i24" => (typedInstN24 lay (progMbT24 lay) P)
local notation "hb24" => (typedBusFacts_progMbT24 lay)

theorem nodeSound24_native :
    NodeSound24 (VSc24N Circuit P) (i24 h hb24) := by
  have hstatic : StaticFacts24 Circuit P := staticOkT24_sound lay (progMbT24 lay) P h
  intro vk c x q hwf hok hvk hg
  obtain ⟨htree, hs, ht⟩ := hg
  rcases hwf.b_le with hb | hb
  · have hc : c = stmtOf x := of_decide_eq_true hok
    rw [witOf6, ite_eq_left hb]
    refine ⟨by simp [length_blocksOfAt, leafCap], ?_⟩
    rw [length_blocksOfAt, treeOk_sound htree, hc, stmtOf, ite_eq_left hb, leafStmtF_eq, hwf.n_eq]
    rfl
  · subst vk
    have hp : (i24 h hb24 x).pw = pwOf Circuit (Lvm6.hdrBytes x) := instPw24 Circuit x
    have ht' : TGoodE Circuit L6 (hb24).depth (pwOf Circuit (Lvm6.hdrBytes x)) (toPair24 q) := hp ▸ ht.1
    obtain ⟨hl, hh, hsig, hsl, hpow⟩ := nodeLinked24 lay P hstatic x q hb hs ht'
    have hx : x.accIn.1.length = phiVarsE := hwf.pt_len
    have ha : AccOkE Circuit (V.accFix x) := ht.2
    have hdec := nodeDecision24 lay P hstatic x q hb hx hs ht' ha
    have hchild : accV (VSc24N Circuit P) x.vk x.c' (Cert.signedChild24 q) = true := by
      apply accV_of_link24 (F := F24N (instN Circuit) P P17T24)
        (isS_of_childHdr24 hl hh) hl (hdrOk_of_childHdr24 hl hh) hpow hdec
      · exact (X.childFits24 q).1
      · exact hsig
    have hc : c = stmtOf x := of_decide_eq_true hok
    have hb0 : x.b ≠ 0 := by rw [hb]; decide
    rw [witOf6, ite_eq_right hb0]
    have hR : Rel (accV (VSc24N Circuit P) x.vk) (leafStmt x.h x.n.toNat) (.leaf (blocksOf q)) := by
      refine ⟨by simp [length_blocksOfAt, leafCap], ?_⟩
      rw [length_blocksOfAt, treeOk_sound htree, hwf.n_eq]
      rfl
    refine ⟨?_, hchild, ?_⟩
    · rw [hc, stmtOf, ite_eq_right hb0, leafStmtF_eq, nodeStmtF_eq]
    · simp only [accV, accWith, Bool.and_eq_true, decide_eq_true_eq, SigOkF_eq, traceDigestF_eq]
      refine ⟨⟨⟨⟨?_, by simp⟩, by simp⟩, hsl⟩, ?_⟩
      · rw [WitnessSending.size_encode_leaf, length_blocksOfAt]
        norm_num
      · rw [V_encode _ hR]
        rfl

noncomputable def nativeChildCertificate24 (vk : Digest) :=
  childCertificate24 (nodeSound24_native lay P h) vk

theorem nativeChildCertificate24_budget (vk : Digest) :
    Scheme.εFS (nativeChildCertificate24 lay P h vk) ≤ (2 : NNReal)⁻¹ ^ 128 :=
  childCertificate24_budget (nodeSound24_native lay P h) vk


end Deployed

#print axioms nodeSound24_native
#print axioms nativeChildCertificate24
#print axioms nativeChildCertificate24_budget

end Lvm6.Node.T24
