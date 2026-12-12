import G3R24PhaseSpec
import G3R24SpongeSpec

set_option autoImplicit false
set_option maxRecDepth 5000

namespace Lvm6.V.T24N

open RecursionFast Lvm.FS Lvm.T
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ty
open scoped ENNReal NNReal

noncomputable def childStepSpec24 (i : Hdr → TyInst6) (vk : Digest) (x : List UInt8) :
    Spec ((scheme24 (instOfTy24 i) vk).P x) (fun h ↦ h = [])
      (fun b h ↦ b = true → ExtGood24 i iface24 openingGood24 x h) (εI6 : ℝ≥0∞) 0 0 :=
  fullStepSpec24 i SP.spongeSpec24 vk x

noncomputable def childCertificate24 {VS : SProg} {i : Hdr → TyInst6}
    (hn : NodeSound24 VS i) (vk : Digest) :
    KCert (scheme24 (instOfTy24 i) vk) (Rel (accV VS vk)) :=
  childKCertZero24 SP.spongeSpec24 hn vk

theorem childCertificate24_errors {VS : SProg} {i : Hdr → TyInst6}
    (hn : NodeSound24 VS i) (vk : Digest) :
    (childCertificate24 hn vk).ε = 0 ∧ (childCertificate24 hn vk).εB = εI6 :=
  childKCertZero24_errors SP.spongeSpec24 hn vk

theorem childCertificate24_budget {VS : SProg} {i : Hdr → TyInst6}
    (hn : NodeSound24 VS i) (vk : Digest) :
    Scheme.εFS (childCertificate24 hn vk) ≤ (2 : ℝ≥0)⁻¹ ^ 128 := by
  apply Scheme.εFS_le_of
  rw [(childCertificate24_errors hn vk).1, (childCertificate24_errors hn vk).2]
  calc
    (0 : ℝ≥0) + εI6 + (2 : ℝ≥0)⁻¹ ^ 139
        ≤ 0 + (εI6 + εL6) + (2 : ℝ≥0)⁻¹ ^ 139 := by gcongr <;> exact le_add_of_nonneg_right zero_le
    _ ≤ (2 : ℝ≥0)⁻¹ ^ 128 := Params17.ledger_total

/-- The mini-bus premises of the existing typed game, stated for the emitted T24 tables. -/
structure TypedBusFacts24 (Ti : TInst6) : Prop where
  depth : ∀ t ∈ Ti.mbT, t.τ ≤ L6.μ
  sc : Lvm.M3.AllSc Ti.mbT
  layout : Lvm.M3.LayOk L6 Ti.mbT
  keys : Lvm.M3.KeysOk Ti.mbT
  fix : Lvm.M3.FixOk Ti.mbT
  mu : (Lvm.M3.inst L6 Ti.mbT depth).μBus = Mb.miniDepth

open Lvm6.Node.T24 (tiOfLM24 staticOkT24_sound)

def typedInstN24 (lay : Lvm.Typed.Lay) (pm : Lvm.Loop.Program × List Lvm.M3.Tab) (P : PT)
    (hg : staticOkT24 (tiOfLM24 lay pm) P = true) (hb : TypedBusFacts24 (tiOfLM24 lay pm)) (x : Hdr) :
    TyInst6 :=
  let Ti := tiOfLM24 lay pm
  let hs := staticOkT24_sound lay pm P hg
  let i := instN Ti x
  ⟨Ti, i.2.1, i.2.2, hb.depth, ⟨hs.layout, hs.one⟩, hs.maps, accFix_len x, hb.sc,
    hb.layout, hb.keys, hb.fix, hs.linear, hb.mu⟩

theorem instOfTy24_native (lay : Lvm.Typed.Lay) (pm : Lvm.Loop.Program × List Lvm.M3.Tab) (P : PT)
    (hg : staticOkT24 (tiOfLM24 lay pm) P = true) (hb : TypedBusFacts24 (tiOfLM24 lay pm)) :
    instOfTy24 (typedInstN24 lay pm P hg hb) = instN (tiOfLM24 lay pm) := rfl

end Lvm6.V.T24N
