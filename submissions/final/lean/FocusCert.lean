import FocusDispatch
set_option maxRecDepth 90000
set_option maxHeartbeats 8000000
namespace Lvm6.FocusWire
open Lvm.Bip (KCertMchg)
open Lvm6.BipBridge (mode4)
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Whir (ASpec)
open Lvm6.XB (pzB capWB htB lvB occB zpB wBB bXB tPB msgsB msgB nChB chainOKB frontDB
  fillTabB reqsB reqOKB fill_okB witOfB RowsDB HeapHoldsB NDB)
open Lvm6.Cert (VScU4 scheme4 schemeBU K0 K4 K0L KLeafU
  K4_ε_eq K4_εB_eq K4_ext_off K4_ext_leaf K0_ε_eq K0_εB_eq K0_ext isBH isB isBH_take DD
  VScU4_other VScU4_isLeaf VScU4_isB VSc6_replays VSc6_off ExtSpec6F esc_of_forall commitsIn_of_follows)
open Lvm6.Subfield32.Snd (P₂ ok₂ SIB SIBMchg followsP₂ qlenAll_P₂ hdrB_of_ok ok_schemeBU hngOf QLenAll)
open scoped NNReal ENNReal
theorem extractB_compact (hB : V.staticOk6 V.base6 = true) (hG : Lvm6.Leaf.Asm.guardLeaf = true)
    (vk : Digest) {c : Digest} {x : List UInt8} {h : List Ev}
    (hok : ok₂ vk c x = true) (hE : Lvm6.Subfield32.Snd.ExtB (V.iBdep (hdrView P17B x)) h) :
    Rel (accV (VScU4 Lvm6.FocusWire.verify) vk) c
      (witOfB (hdrView P17B x) (pick6 Lvm6.Subfield32.Deployed.IDB h)) := by
  obtain ⟨hp, q, hq, hGood⟩ := hE
  obtain ⟨hb, hc, hvk, hx⟩ := hdrB_of_ok hok
  have hpick : pick6 Lvm6.Subfield32.Deployed.IDB h = q := Cert.pick6_eq (I := Lvm6.Subfield32.Deployed.IDBc) hp hq
  rw [hpick]
  exact NodeB.nodeB hB hG Lvm6.FocusWire.verify vk c (hdrView P17B x) q hc hvk hb hx hGood

private theorem εIB_add_εL6_lt_one : Params17BS.εIB + εL6 < 1 := by
  rw [← NNReal.coe_lt_coe]
  push_cast [Params17BS.εIB, εL6]
  norm_num

private theorem εIB_lt_one : Params17BS.εIB < 1 := by
  rw [← NNReal.coe_lt_coe]
  push_cast [Params17BS.εIB]
  norm_num

set_option maxRecDepth 4000 in
/-- Abstracted over `P` so Lean never unfolds `progB` during elaboration. -/
noncomputable def KBcompactG (P : List UInt8 → VerifierProgram Bool)
    (SI : ∀ x, Spec (P x) (fun h ↦ h = [])
      (fun b h ↦ b = true → Lvm6.Subfield32.Snd.ExtB (V.iBdep (hdrView P17B x)) h ∧ Lvm6.Subfield32.Snd.RGB h)
      ((Params17BS.εIB : ℝ≥0) : ℝ≥0∞) 0 0)
    (hF : ∀ x, Follows (P x) (opsOf (levsB P17B) (sched6B P17B)))
    (hB : V.staticOk6 V.base6 = true) (hG : Lvm6.Leaf.Asm.guardLeaf = true) (vk : Digest) :
    KCert (schemeBU (V.Φ6 V.base6 hB) vk P (ok₂ vk)) (Rel (accV (VScU4 Lvm6.FocusWire.verify) vk)) :=
  kcertOfInv (S := schemeBU (V.Φ6 V.base6 hB) vk P (ok₂ vk)) (εI := Params17BS.εIB) (εL := εL6)
    (Ext := fun x h ↦ Lvm6.Subfield32.Snd.ExtB (V.iBdep (hdrView P17B x)) h ∧ Lvm6.Subfield32.Snd.RGB h)
    SI zero_le (hngOf P fun x ↦ @Follows.noGrind Bool (P x) _ (hF x))
    (fun _ _ ↦ False) (fun _ ↦ not_false) (fun _ _ _ _ ↦ not_false) (fun _ _ _ _ _ ↦ not_false)
    (fun _ _ _ _ _ ↦ by rw [esc_of_forall (fun _ => not_false)]; exact zero_le)
    εIB_add_εL6_lt_one
    (fun _ (x : List UInt8) h ↦ witOfB (hdrView P17B x) (pick6 Lvm6.Subfield32.Deployed.IDB h))
    (fun {c x _} hok _ _ hE _ _ ↦ Lvm6.FocusWire.extractB_compact hB hG vk
      ((ok_schemeBU (V.Φ6 V.base6 hB) vk P (ok₂ vk) c x).symm.trans hok) (And.left hE))

/-- Unified MCHG + P17 + Pure-Leaf_16 knowledge certificate (`KCertMchg`) for the 3-shape union scheme. -/
noncomputable def KMcompactG (P : List UInt8 → VerifierProgram Bool)
    (SI : ∀ x, Spec (P x) (fun h ↦ h = [])
      (fun b h ↦ b = true → Lvm6.Subfield32.Snd.ExtB (V.iBdep (hdrView P17B x)) h ∧ Lvm6.Subfield32.Snd.RGB h)
      ((Params17BS.εIB : ℝ≥0) : ℝ≥0∞) 0 0)
    (hSIM : ∀ x, ASpec (P x) (fun h ↦ h = [])
      (fun b h ↦ b = true → Lvm6.Subfield32.Snd.ExtB (V.iBdep (hdrView P17B x)) h ∧ Lvm6.Subfield32.Snd.RGB h)
      ((Params17BS.εIB : ℝ≥0) : ℝ≥0∞))
    (hF : ∀ x, Follows (P x) (opsOf (levsB P17B) (sched6B P17B)))
    (hB : V.staticOk6 V.base6 = true) (hG : Lvm6.Leaf.Asm.guardLeaf = true) (vk : Digest) :
    KCertMchg (scheme4 (V.Φ6 V.base6 hB) vk P (ok₂ vk)) mode4
      (Rel (accV (VScU4 Lvm6.FocusWire.verify) vk)) where
  K0 := K4 hB Lvm6.FocusWire.verify P (ok₂ vk) vk (KBcompactG P SI hF hB hG vk)
  εM := Params17BS.εIB
  εM_lt_one := εIB_lt_one
  PostM := fun x b h => b = true →
    Lvm6.Subfield32.Snd.ExtB (V.iBdep (hdrView P17B x)) h ∧ Lvm6.Subfield32.Snd.RGB h
  specM := fun x _ hmx => by
    have hxb : isBH x = true := by
      unfold mode4 at hmx; cases hb : isBH x <;> simp [hb] at hmx ⊢
    have hP : (scheme4 (V.Φ6 V.base6 hB) vk P (ok₂ vk)).P x = P x := by
      show (if isBH x = true then P x else _) = _; rw [hxb]; rfl
    rw [hP]
    exact hSIM x
  extM := fun _ x h => witOfB (hdrView P17B x) (pick6 Lvm6.Subfield32.Deployed.IDB h)
  extractM := fun {c x h_act h_rep} hpre _ hmx hsnq hpost => by
    have hxb : isBH x = true := by
      unfold mode4 at hmx; cases hb : isBH x <;> simp [hb] at hmx ⊢
    have hok0 : (scheme4 (V.Φ6 V.base6 hB) vk P (ok₂ vk)).ok c x = true :=
      (Bool.and_eq_true _ _ |>.mp hpre).1
    have hok : ok₂ vk c x = true := by
      change (if isBH x = true then ok₂ vk c x else _) = true at hok0
      rwa [hxb, ite_eq_left rfl] at hok0
    have hE_act : Lvm6.Subfield32.Snd.ExtB (V.iBdep (hdrView P17B x)) h_act :=
      (Lvm6.BipBridge.SameNQ.extB_iff (V.iBdep (hdrView P17B x)) hsnq).mpr (hpost rfl).1
    exact Lvm6.FocusWire.extractB_compact hB hG vk hok hE_act

noncomputable def focusK (hB : V.staticOk6 V.base6 = true) (hG : Lvm6.Leaf.Asm.guardLeaf = true) (vk : Digest) :=
  KMcompactG P₂ (SIB hB hG) (SIBMchg hB hG) followsP₂ hB hG vk

#print axioms focusK
theorem focus_budget (hB : V.staticOk6 V.base6 = true) (hG : Lvm6.Leaf.Asm.guardLeaf = true) (vk : Digest) :
    let K := focusK hB hG vk
    max (K.K0.ε + K.K0.εB) K.εM ≤ 2046 / 2^139 := by
  let KB := KBcompactG P₂ (SIB hB hG) followsP₂ hB hG vk
  change max ((K4 hB verify P₂ (ok₂ vk) vk KB).ε + (K4 hB verify P₂ (ok₂ vk) vk KB).εB) Params17BS.εIB ≤ _
  rw [K4_ε_eq,K4_εB_eq,show KB.ε = 0 from rfl,show KB.εB = Params17BS.εIB + 0 from rfl,
    max_self,zero_add,add_zero,add_zero]
  rw [← NNReal.coe_le_coe]
  push_cast [εI6,Params17BS.εIB]
  norm_num
#print axioms focus_budget
end Lvm6.FocusWire
