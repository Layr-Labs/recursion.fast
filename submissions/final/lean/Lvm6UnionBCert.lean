-- New for H6 (L2, shape B): the certificate of the three-shape submission `submissionOf (VScU3 VSB) EX extX` from
-- the two-shape extractor's obligations at the three-shape relation and shape B's obligations (`ObligB`), and the
-- two-shape obligations discharged for the three-shape extractor `EXU3` (its `P17` and `P17H` sides are the deployed
-- ones off `pzB`: `EXU3_eq`).
import Lvm6UnionBSnd
import Lvm6XBFront

/-!
# The three-shape certificate

* **`ObligB hB VSB EX vk`**: shape B's obligations at a guard witness (program, check, certificate within `KU`'s
  bounds, schedule, refinement, extraction).
* **`certifiedU3_of`**: `CertificateR declared6 (submissionOf (VScU3 VSB) EX extX)` from `Computes`, the size, the
  `W` branch, the `P17` side and `ObligB` (with `VSB` off when the guard is off and within `qVlvm`).
* **`hEA_U3`**: the `P17` side of `EXU3 (accV (VScU3 VSB)) DD decG decB` (the `P17H` branch `decG` of the extractor is
  kept as it is deployed; the final verifier never accepts version 2, so it carries no obligation).
* **`certifiedU3X`**: the three-shape submission over the deployed `P17`/`P17H` descents and a shape-B branch
  `decBOf frontIRB descB` is certified from `DescOkG descB`, its size and `ObligB`.
-/

set_option autoImplicit false

namespace Lvm6.Cert

open RecursionFast Lvm.T Lvm.FS Lvm.X LeanVM.Parameters
open RecursionFast.WitnessSending (decode)
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.X (ExtSpec6 EX6D EXU extXU decGOf frontIRG DescOkG)
open Lvm6.XB (EXU3 extXU3 decBOf frontIRB pzB)
open scoped NNReal ENNReal

/-- **Shape B's obligations** at a guard witness `hB` and key `vk`: a program `P₂` and header check `ok₂`, a knowledge
certificate `KB` of `schemeBU` within `KU`'s bounds, `P₂`'s commitments at `P17B`'s shapes, the refinement of `VSB`
by `schemeBU`, and the version-3 extraction at the three-shape certificate. -/
def ObligB (hB : V.staticOk6 V.base6 = true) (VSB : SProg) (EX : Digest → Proof → Log → Option Wit)
    (vk : Digest) : Prop :=
  ∃ (P₂ : List UInt8 → VerifierProgram Bool) (ok₂ : Digest → List UInt8 → Bool)
    (KB : KCert (schemeBU (ΦU hB) vk P₂ ok₂) (Rel (accV (VScU3 VSB) vk))),
    KB.ε ≤ (K0 hB VSB vk).ε ∧ KB.εB ≤ (K0 hB VSB vk).εB ∧
    (∀ x, isBH x = true → Follows (P₂ x) (opsOf (levsB P17B) (sched6B P17B)) ∧ QLen XB.tPB (P₂ x)) ∧
    (∀ L c π, isS π = true → isB π = true → (VSB vk c π).runLog L = some true →
      ((schemeBU (ΦU hB) vk P₂ ok₂).V c π).runLog L = some true) ∧
    (∀ L c π, isS π = true → isB π = true → L.length ≤ logCap →
      Scheme.μ (K3 hB VSB P₂ ok₂ vk KB) L < 1 → ((scheme3 (ΦU hB) vk P₂ ok₂).V c π).runLog L = some true →
      (∃ w, EX c π L = some w ∧ Rel (accV (VScU3 VSB) vk) c w) ∨
        EX c π L = (scheme3 (ΦU hB) vk P₂ ok₂).Ex (K3 hB VSB P₂ ok₂ vk KB).ext c π L)

/-- With the guard off and `VSB` off, the three-shape branch rejects everything. -/
theorem VScU3_off (VSB : SProg) (h : ¬ V.guard6 = true) (hBoff : VSB = W.VSoff) : VScU3 VSB = W.VSoff := by
  funext vk c π
  have h6 : VSc6 = W.VSoff := by rw [VSc6_eq]; exact VSF6_off h
  rw [VScU3, h6, hBoff]
  split <;> rfl

/-- **The three-shape branch asks at most `qVlvm` queries** when `VSB` does. -/
theorem queries_VScU3 (VSB : SProg) (hq : ∀ H vk c π, ((VSB vk c π).queries H).length ≤ qVlvm)
    (H : ByteArray → Digest) (vk c : Digest) (π : Proof) : ((VScU3 VSB vk c π).queries H).length ≤ qVlvm := by
  unfold VScU3
  split
  · exact hq H vk c π
  · rw [VSc6_eq]
    exact (V.queries_VSF6 V.base6 vk c π H).trans (by decide)

/-- **The certificate of the three-shape submission**, for every extractor program that computes `EX` within `fuel6`,
fits `progCap`, decodes `W` proofs, agrees with the deployed `P17` extractor at `P17`'s size (searching under the
three-shape acceptance), and meets shape B's obligations (P17 + B; `P17H` is dropped). -/
theorem certifiedU3_of (VSB : SProg) (hBoff : ¬ V.guard6 = true → VSB = W.VSoff)
    (hqB : ∀ H vk c π, ((VSB vk c π).queries H).length ≤ qVlvm)
    {EX : Digest → Proof → Log → Option Wit} {extX : XProg}
    (hc : Computes extX EX fuel6) (hsz : extX.body.size ≤ progCap)
    (hEW : ∀ c π L, isS π = false → EX c π L = decode π)
    (hEA : ∀ c π L, π.size = X.pz6 → EX c π L = EX6D (accV (VScU3 VSB)) DD c π L)
    (hO : ∀ (hB : V.staticOk6 V.base6 = true) vk, ObligB hB VSB EX vk) :
    CertificateR declared6 (submissionOf (VScU3 VSB) EX extX) := by
  refine certified_ofS (fun H vk c π _ => queries_VScU3 VSB hqB H vk c π) hc hsz hEW fun vk => ?_
  by_cases hg : V.guard6 = true
  · obtain ⟨P₂, ok₂, KB, h1, h2, hF, hR, hE⟩ := hO hg vk
    exact sSoundU3_on hg VSB P₂ ok₂ vk EX hEA KB h1 h2
      (fun x hx => commitsIn_of_follows _ _ (hF x hx).1 fun _ _ h => h) hR hE
  · rw [VScU3_off VSB hg (hBoff hg)]
    exact W.sSound_off EX vk

/-! ## The two-shape obligations for `EXU3` -/

/-- **The `P17` side of the three-shape extractor.** -/
theorem hEA_U3 (VSB : SProg) (decG decB : XIR) :
    ∀ c π L, π.size = X.pz6 → EXU3 (accV (VScU3 VSB)) DD decG decB c π L = EX6D (accV (VScU3 VSB)) DD c π L :=
  fun c π L hs => by
    rw [XB.EXU3_eq _ _ _ _ (by rw [hs]; simp only [X.pz6]; norm_num) (by rw [hs]; simp only [X.pz6, pzB]; omega)]
    exact X.EXU_P17 _ _ _ hs

/-- **The three-shape submission over the deployed descents is certified** given a shape-B descent with `DescOkG`,
at most `300,000` statements, and shape B's obligations for the resulting extractor. -/
theorem certifiedU3X (VSB : SProg) (hBoff : ¬ V.guard6 = true → VSB = W.VSoff)
    (hqB : ∀ H vk c π, ((VSB vk c π).queries H).length ≤ qVlvm) {descB : XIR} (hDB : XB.DescOkGB descB)
    (hszB : sizeIR descB ≤ 300000)
    (hO : ∀ (hB : V.staticOk6 V.base6 = true) vk, ObligB hB VSB
      (EXU3 (accV (VScU3 VSB)) DD (decGOf frontIRG XG.descG) (decBOf frontIRB descB)) vk) :
    CertificateR declared6 (submissionOf (VScU3 VSB)
      (EXU3 (accV (VScU3 VSB)) DD (decGOf frontIRG XG.descG) (decBOf frontIRB descB))
      (extXU3 DD (decGOf frontIRG XG.descG) (decBOf frontIRB descB))) :=
  certifiedU3_of VSB hBoff hqB (XB.computesU3B _ X.descOk6_FDep (X.decOkG_of XG.descOkG) hDB)
    (XB.sizeU3B hszB) (XB.wBranchU3 _ _ _ _) (hEA_U3 VSB _ _) hO

end Lvm6.Cert
