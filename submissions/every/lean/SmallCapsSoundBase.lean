import SmallCapsFastReader
import Lvm6CertMA
import Lvm6CertPhases
import Lvm6CertOpen
import Lvm6XCorrect
import Lvm6VHdr

set_option autoImplicit false

namespace Multiproof.SmallCaps

open RecursionFast Lvm.T LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6 Lvm6.X Lvm6.V Lvm6.Cert
open scoped NNReal

/-- **An invariant that always holds is never escaped.** -/
theorem esc_of_forall {D : List Ev → Prop} (hD : ∀ h, D h) :
    ∀ (p : VerifierProgram Bool) (h : List Ev), esc D h p = 0
  | .ret true, h => by simp [esc, hD h]
  | .ret false, h => by simp [esc]
  | .fail, h => by simp [esc]
  | .read k, h => by simp [esc, hD h]
  | .grind b k, h => by simp [esc, hD h]
  | .commit ht w k, h => by simp [esc, hD h]
  | .sample k, h => by simp [esc, esc_of_forall hD (k _)]
  | .query i ps k, h => by
    simp only [esc]
    split
    · exact esc_of_forall hD _ _
    · rfl

/-! ## The header -/

/-- **`Stmt.hdrView_okV` without the length premise**: a header the scheme's check accepts has a well-formed
view whose statement is `c` and whose key is `vk`. Both header lemmas use `hdrView_of_ok`. -/
theorem hdrView_ok (vk c : Digest) (x : List UInt8)
    (h : V.hdrOkWith leafStmt nodeStmt (2 ^ P17.logN) vk c ⟨x.toArray⟩ = true) :
    HdrWF P17 (hdrView P17 x) ∧ stmtOk c (hdrView P17 x) = true ∧ (hdrView P17 x).vk = vk :=
  hdrView_of_ok P17 vk c x h

/-- **The scheme's check gives the header's view**: `hdrView_ok` at `schemeOf prog P17 vk`'s `ok`. -/
theorem hdrView_ok_of {prog : Shape → Digest → List UInt8 → VerifierProgram Bool} {vk c : Digest}
    {x : List UInt8} (hok : (schemeOf prog P17 vk).ok c x = true) :
    HdrWF P17 (hdrView P17 x) ∧ stmtOk c (hdrView P17 x) = true ∧ (hdrView P17 x).vk = vk :=
  hdrView_ok vk c x hok

/-! ## The extraction -/

/-- **The pinned pick is the candidate**: on a pinned history, `pick6` is any candidate. -/
theorem pick6_eq {I : OpeningIface} {h : List Ev} {q : Stack} (hp : I.pinned h) (hq : q ∈ I.cands h) :
    pick6 I h = q :=
  I.pinned_sub h hp (pick6_mem ⟨q, hq⟩) hq


def fastVerifier : SProg := fun vk c p =>
  if h : guard6 = true then
    runSmallCaps shV6 (FB (inst6F base6 h) phiFast6 P17) vk c p
  else .ret false

theorem fastDecision_eq (h : guard6 = true) (vk : Digest) :
    FB (inst6F base6 h) phiFast6 P17 = F6 (phasesV (inst6 base6 h)) P17 vk := by
  change FB (inst6F base6 (show staticOk6 base6 = true from h)) phiFast6 P17 = _
  rw [FB_eq, phiFast6_eq, FH_eq, inst6F_eq base6 (show staticOk6 base6 = true from h)]
  funext p acc
  exact F_eq_phi (inst6 base6 h) base6.P (fun _ => (staticOk6_ok h).tyLay)
    (fun _ => phiChk_ok (staticOk6_ok h).lay (staticOk6_ok h).phi)
    (fun _ => (staticOk6_ok h).regs) (maok6 base6 h) P17 rfl vk p acc

theorem fastVerifier_on (h : guard6 = true) :
    fastVerifier = layeredVS (phasesV (inst6 base6 h)) := by
  funext vk c p
  simp only [fastVerifier, dif_pos h, fastDecision_eq h vk, layeredVS, shV6]

noncomputable def layeredWitness (I : OpeningIface) (_ : Digest) (x : List UInt8) (h : List Ev) : Wit :=
  let q := pick6 I h
  witOf6 (hdrView P17 x) q (childFromPhysical (Node.Asm.trOfS q) (Node.Asm.σOfS q)) (Node.Asm.σlOfS q)

noncomputable def layeredEvidence (h : guard6 = true) (vk : Digest) :
    Ext6 (schemeOf (prog6 (Φ6 base6 h)) P17 vk) (Rel (accV fastVerifier vk))
      (G6 (fun _ q => SP.SGood6 q) (fun x q => Ty.TGood6 (inst6 base6 h x) q)) where
  BL _ _ := False
  BL_nil _ := not_false
  BL_read _ _ _ _ := not_false
  BL_commit _ _ _ _ _ := not_false
  BL_group _ _ _ _ _ := by rw [esc_of_forall (fun _ => not_false)]; exact zero_le
  ext := layeredWitness (Whir.I6 P17)
  extract hok _ _ good _ _ := by
    obtain ⟨⟨pinned, q, candidate, tree, sponge, typed⟩, -⟩ := good
    obtain ⟨hwf, hst, hvk⟩ := hdrView_ok_of hok
    rw [fastVerifier_on h]
    unfold layeredWitness
    rw [pick6_eq pinned candidate]
    exact Node.Asm.node6V_base6 h _ _ _ _ hwf hst hvk ⟨tree,sponge,typed⟩

noncomputable def layeredCert (vk : Digest) (h : guard6 = true) :=
  kcertAsmG (phaseSpecs6 base6 h) (openGood6 base6 h) (phasesFollow6 base6 h) vk (layeredEvidence h vk)

end Multiproof.SmallCaps
