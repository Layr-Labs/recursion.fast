import LvmCompileCodec
import LvmCompileFinal
import RecursionFast.Library.PaperTheorem
section
namespace Lvm.FS
open LeanVM.Parameters RecursionFast
open LeanVM.Protocol.Compile hiding Proof
open scoped NNReal
namespace Scheme
variable {S:Scheme} {R:Digest→Wit→Prop}
noncomputable def kstate_of_kcert (K:KCert S R) (F:Fmt K) :
    KState R S.V (S.Ex K.ext) (max (εFS K) F.εCap) where
  μ:=μC K F
  empty:=muC_empty K F
  step L q hl hμ hq:=mu_step K F L q hl hμ hq
  final L c π _ hμ hacc:=final_law K L c π (muC_lt_one hμ).2 hacc
theorem εFS_le_of (K:KCert S R) (h:K.ε + K.εB + 7 * (2:ℝ≥0)⁻¹ ^ 133≤(2:ℝ≥0)⁻¹ ^ 128) :
    εFS K≤(2:ℝ≥0)⁻¹ ^ 128:=by
  unfold εFS
  exact (add_le_add le_rfl badCount_div_le).trans h
end Scheme
def KState.congr {R:Digest→Wit→Prop} {V V':Digest→Proof→OProg Bool}
    {E E':Digest→Proof→Log→Option Wit} {ε:ℝ≥0} (k:KState R V E ε)
    (h : ∀ L c π,L.length≤logCap→k.μ L < 1→(V' c π).runLog L=some true →
      (∃ w,E' c π L=some w∧R c w) ∨
        ((V c π).runLog L=some true∧E' c π L=E c π L)) :
    KState R V' E' ε where
  μ:=k.μ
  empty:=k.empty
  step:=k.step
  final L c π hl hμ hacc:=by
    rcases h L c π hl hμ hacc with hw | ⟨hv,he⟩
    · exact hw
    · rw [he]; exact k.final L c π hl hμ hv
end Lvm.FS
end
