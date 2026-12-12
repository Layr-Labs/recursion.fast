import G3CopyAcc24

/-! Direct applications to the R11F certificate. -/
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 700000

namespace Lvm6.Node.T24

open RecursionFast Lvm.Typed Lvm.FS Lvm.T LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ty Lvm6.V.T24N Lvm6.NodeB.T24H
open scoped NNReal ENNReal

attribute [local irreducible] progMbT24

section Native

variable (lay : Lay) (P : V.PT)
local notation "Circuit" => (tiOfLM24 lay (progMbT24 lay))

/-- The remaining static premise of KBfinal24 follows from the same startup
check and the height bound on the emitted tables. -/
theorem copyStaticB24 (h : staticOkT24 Circuit P = true) (x : Hdr) :
    PhB.StaticB (V.T24B.iBfast24 Circuit x).Ti (V.T24B.iBfast24 Circuit x).tabs
      (V.T24B.iBfast24 Circuit x).acc := by
  have hg := staticOkT24_sound lay (progMbT24 lay) P h
  refine VB.T24H.staticB24 Circuit (staticFactsOk24 hg) hg.maps ?_ x
  rw [copyTables24 lay]
  exact mbTOf24_τ _ _ _

/-- The R11F Shape B certificate with all copy, table and static arguments supplied. -/
noncomputable def KBfinal24_native (h : staticOkT24 Circuit P = true) (Φ : Phases) (vk : Digest) :
    KCert (Cert.schemeBU Φ vk (VB.R11F.P₂24 Circuit) (VB.R11F.ok₂24 Circuit vk))
      (Rel (accV (V.T24B.VScU3T24 Circuit P) vk)) :=
  KBfinal24 Circuit P (mbPar24 lay) (copyWa24 lay) (copyWv24 lay)
    (copyAcc24 lay P h) (copyTables24 lay) rfl Φ vk (copyStaticB24 lay P h)

theorem KBfinal24_native_errors (h : staticOkT24 Circuit P = true) (Φ : Phases) (vk : Digest) :
    (KBfinal24_native lay P h Φ vk).ε = 0 ∧ (KBfinal24_native lay P h Φ vk).εB = εI6 :=
  ⟨rfl, add_zero εI6⟩

end Native

section Decoded

variable {layout classes : String} {Ti : TInst6} {P : V.PT}

/-- A successful artifact decode identifies the exact generated program and tables.
This lemma is symbolic in both strings. -/
theorem copyOrigin24 (hd : tiOfHex layout classes = some (Ti, P)) :
    Ti = tiOfLM24 Ti.lay (progMbT24 Ti.lay) := by
  unfold tiOfHex at hd
  cases he : LayData.LayP.ofHex layout with
  | none => simp [he] at hd
  | some p =>
    rw [he, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hd
    rw [← hd.1]
    rfl

/-- Interface for callers whose instance is named by the decoder result. -/
theorem copyAcc24_of_hex (hd : tiOfHex layout classes = some (Ti, P)) (h : staticOkT24 Ti P = true) :
    CopyAcc24 Ti P (mbPar24 Ti.lay) (copyWa24 Ti.lay) (copyWv24 Ti.lay) := by
  rw [copyOrigin24 hd] at h ⊢
  exact copyAcc24 Ti.lay P h

noncomputable def KBfinal24_of_hex (hd : tiOfHex layout classes = some (Ti, P))
    (h : staticOkT24 Ti P = true) (Φ : Phases) (vk : Digest) :
    KCert (Cert.schemeBU Φ vk (VB.R11F.P₂24 Ti) (VB.R11F.ok₂24 Ti vk))
      (Rel (accV (V.T24B.VScU3T24 Ti P) vk)) := by
  rw [copyOrigin24 hd] at h ⊢
  exact KBfinal24_native Ti.lay P h Φ vk

end Decoded
end Lvm6.Node.T24
