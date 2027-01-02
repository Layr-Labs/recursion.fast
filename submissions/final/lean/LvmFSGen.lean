import LvmCompileCodec
import LvmCompileFinal
import RecursionFast.Library.PaperTheorem

-- (GOLF2: 18 declarations that `certified` does not use moved verbatim to `LvmE2QPinOpenFOff`, outside its import closure.)

-- ===== merged from `LvmCompileKS` (GOLF module merge: `LvmCompileKS.lean` is now a stub importing `LvmCertS`) =====
section
-- WP-5 (FS). New for lvm (BLUEPRINT §7.1, §7.3): the generic Fiat–Shamir compiler theorem.

/-!
# The compiler theorem

**`kstate_of_kcert`**: a knowledge certificate `K` for the scheme `S`, under its message format `F`
(`Fmt`: the cap offsets of node messages), gives the Library's knowledge state for the compiled verifier
`S.V` and the specification extractor `S.Ex K.ext`, at the error `max (εFS K) F.εCap`:

`εFS K = K.ε + K.εB + badCount / 2^256`  (`badCount / 2^256 ≤ 7·2^-133`), a query that is no 64-byte one;
`F.εCap = capCount N / 2^256 ≤ 2^-128` (`N ≤ 205`), a 64-byte query (bad answers and cap hits, no group).

**`kstate_of_kcert`**: the knowledge state at `max (εFS K) F.εCap`; with the query bound `qV` of the compiled
verifier, `KState.ks` gives the contract's knowledge soundness at that error.

**`εFS_le_of`**: `ε + εB + 7·2^-133 ≤ 2^-128` gives `εFS K ≤ 2^-128` (the contract's cap);
**`εFS_le`**: the special case `ε ≤ 2^-129`, `εB ≤ 2^-130`.

**`KState.congrE`**: an extractor that agrees with the specification extractor on accepted proofs
over logs of potential below `1` inherits the knowledge state (for the extractor program).
**`KState.congrV`**: a verifier whose acceptance implies the compiled verifier's inherits it (for a
fast verifier that refines `S.V`). **`KState.congr`** (both, plus a executable branch): a verifier
`V'` and extractor `E'` such that, on logs of potential below `1`, every proof `V'` accepts is
either extracted natively (the `W` kind) or accepted by `V` with `E' = E` there (the `S` kind).

The hypotheses are the certificate's fields; the scheme's fields (`enc_inj`, `q0_short`,
`chal_sum`) are facts about the encoding. No length rule is needed: every Fiat–Shamir query is
checked against `queryCap` at run time, and the forest classifies entries by the program.
-/

namespace Lvm.FS

open LeanVM.Parameters RecursionFast
open LeanVM.Protocol.Compile hiding Proof  -- INT-1: WP-2's DSL also has a `Proof`; here it is `RecursionFast.Proof`
open scoped NNReal

namespace Scheme

variable {S : Scheme} {R : Digest → Wit → Prop}

/-- **The Fiat–Shamir compiler theorem** (knowledge state), under the message format `F`. -/
noncomputable def kstate_of_kcert (K : KCert S R) (F : Fmt K) :
    KState R S.V (S.Ex K.ext) (max (εFS K) F.εCap) where
  μ := μC K F
  empty := muC_empty K F
  step L q hl hμ hq := mu_step K F L q hl hμ hq
  final L c π _ hμ hacc := final_law K L c π (muC_lt_one hμ).2 hacc

/-- **The ε budget** (general form): the groups and the luck fit the contract's cap `2^-128` when
they leave room for the hash term. -/
theorem εFS_le_of (K : KCert S R) (h : K.ε + K.εB + 7 * (2 : ℝ≥0)⁻¹ ^ 133 ≤ (2 : ℝ≥0)⁻¹ ^ 128) :
    εFS K ≤ (2 : ℝ≥0)⁻¹ ^ 128 := by
  unfold εFS
  exact (add_le_add le_rfl badCount_div_le).trans h

end Scheme

/-- **Transfer to a dispatching verifier**: every proof `V'` accepts on a log of potential below
`1` is either extracted by `E'` directly, or accepted by `V` with `E'` agreeing with `E`. -/
def KState.congr {R : Digest → Wit → Prop} {V V' : Digest → Proof → OProg Bool}
    {E E' : Digest → Proof → Log → Option Wit} {ε : ℝ≥0} (k : KState R V E ε)
    (h : ∀ L c π, L.length ≤ logCap → k.μ L < 1 → (V' c π).runLog L = some true →
      (∃ w, E' c π L = some w ∧ R c w) ∨
        ((V c π).runLog L = some true ∧ E' c π L = E c π L)) :
    KState R V' E' ε where
  μ := k.μ
  empty := k.empty
  step := k.step
  final L c π hl hμ hacc := by
    rcases h L c π hl hμ hacc with hw | ⟨hv, he⟩
    · exact hw
    · rw [he]; exact k.final L c π hl hμ hv

end Lvm.FS
end
