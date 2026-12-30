-- M-s3: the D = 3, S = 8 form (before S4), kept for its shared lemmas; names with an S4 counterpart carry `_d3`.
-- New for lvm6 (WP SPH): the sponge phase of `prog6` (FORMAT6 v2.5.3 §6.3): K1's caller and core
-- `spCaller6 13`, then season 1's link `ksLinkProgE2 13 10 contRows6_d3`, the output placed on the stack
-- as WP S's `TreeOut` (the sponge slices and claims 16–45 of §6.5).
import Lvm6KProgS6
import Lvm6KMultiHeadD3
import Lvm6FormatP17
import LvmE2VProgKS

/-!
# The sponge phase `spongePhase6_d3`

Zero-RMFE multi-segment (`D = 3, S = 8`, `κ_s = 12`) sponge caller `KB.spCaller6Multi_d3 12`, then season 1's link
`ksLinkProgE2 12 10 contRows6_d3`, placed on Strike 2A (`place17`, 42 lanes):
* `SP`: slots 0–3 (active sub-slots `0..199` of `2^20` at offset `0`, selector `0` on `4` bits);
* `STREAM`: slot 8 (word `17x + ℓ + 2^18·8`);
* `Y`: `3·2^18 + 32·2^12` (`yIdx = 224`, 25 lanes of `2^12`);
* `X`: `3·2^18 + 8·2^12` (`xIdx = 800`, 17 lanes of `2^10`, `xGrp = 5`).
-/

set_option autoImplicit false

namespace Lvm6.SP

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Lvm.E2V Finset

/-- **The continuation rows of check L3** (M-c7, stage 2: `B = 2,934`; stage 1 had `B = 3,047`; `K₁ = 3,471`,
`K₂ = 3,936`). -/
def contRows6_d3 : List ℕ :=
  ((List.range (2934 - 1)).map (· + 1) ++ (List.range 31).map (3471 + 1 + ·)) ++
    (List.range 31).map (3936 + 1 + ·)

/-- What the link returns: `kchal = ρ ++ λ`, `(ρ', final)`, `vals = (Y, in, M, X)`. -/
abbrev LinkOut : Type := List E2 × (List E2 × E2) × List E2

/-- Claim 16: `sp̃(r, ϱm) = c_out` on `SP` (block `2` of `2^20`, selector `2` on `2` bits). -/
def cOut (o : K.SpOut) : StackClaim6 :=
  (fun pt ↦ eqPt (o.1 ++ o.2.2.1.ϱm ++ bitsF 2 2) pt, o.2.2.1.cout)

/-- Claim `17 + ℓ`: `Ỹ_ℓ(r) = v_ℓ` (block `736 + ℓ` of `2^12` words). -/
def cTied_d3 (o : K.SpOut) (l : ℕ) : StackClaim6 :=
  (fun pt ↦ eqPt (o.1 ++ bitsF (736 + l) 10) pt, o.2.1.getD l 0)

/-- Claim 42: `Σ_{ℓ<25} eq(λ, ℓ)·Ỹ_ℓ(ρ') = Y`. -/
def cY_d3 (lk : LinkOut) : StackClaim6 :=
  (fun pt ↦ ∑ l ∈ range 25, eqAtF (lk.1.drop 12) l * eqPt (lk.2.1.1 ++ bitsF (736 + l) 10) pt,
    lk.2.2.getD 0 0)

/-- Claim 43: `Σ_{ℓ<25} eq(λ, ℓ)·sp̃(ρ', slot ℓ) = in` (block `512 + ℓ`). -/
def cIn (lk : LinkOut) : StackClaim6 :=
  (fun pt ↦ ∑ l ∈ range 25, eqAtF (lk.1.drop 12) l * eqPt (lk.2.1.1 ++ bitsF (512 + l) 10) pt,
    lk.2.2.getD 1 0)

/-- Claim 44: `Σ_{ℓ<17} eq(λ, ℓ)·Σ_{x<3072} eq(ρ', x)·M(x, ℓ) = M`, `M(x, ℓ)` the stream word
`17x + ℓ` (at `45·2^16`). -/
def cM_d3 (lk : LinkOut) : StackClaim6 :=
  (fun pt ↦ ∑ i ∈ range 17 ×ˢ range 3072, eqAtF (lk.1.drop 12) i.1 * eqAtF lk.2.1.1 i.2 *
      eqPt (bitsF (17 * i.2 + i.1 + 2 ^ 16 * 45) 22) pt,
    lk.2.2.getD 2 0)

/-- Claim 45: `Σ_{ℓ<17} eq(λ, ℓ)·X̃_ℓ(ρ'_{<10}) = X` (block `2848 + ℓ` of `2^10` words). -/
def cX_d3 (lk : LinkOut) : StackClaim6 :=
  (fun pt ↦ ∑ l ∈ range 17, eqAtF (lk.1.drop 12) l *
      eqPt (lk.2.1.1.take 10 ++ bitsF (2848 + l) 12) pt,
    lk.2.2.getD 3 0)

/-- **The sponge batch's output as WP S's `TreeOut`** (FORMAT6 §6.5 order, claims 16–45). -/
def spS_d3 (o : K.SpOut) (lk : LinkOut) : TreeOut :=
  ⟨⟨o.2.2.2.pt ++ bitsF 2 2, fun z ↦ o.2.2.2.s.getD z 0⟩,
    cOut o :: ((List.range 25).map (cTied_d3 o) ++ [cY_d3 lk, cIn lk, cM_d3 lk, cX_d3 lk])⟩

/-- The shapes the sponge phase serves: a stack of `2^22` words and `P17`'s multi-segment sponge items. -/
def SpShapeOK_d3 (sh : Shape) : Prop := sh.M = 22 ∧ sh.spongePart = P17.spongePart

instance (sh : Shape) : Decidable (SpShapeOK_d3 sh) := by
  unfold SpShapeOK_d3; infer_instance

/-- The multi-segment caller and core (`2^12` rows, `D = 3, S = 8`, 25 tied lanes), the link (`xl = 10`), the placement. -/
def spongeBody_d3 : VerifierProgram TreeOut :=
  KB.spCaller6Multi_d3 12 >>= fun o ↦ ksLinkProgE2 12 10 contRows6_d3 >>= fun lk ↦ pure (spS_d3 o lk)

/-- **The sponge phase of `prog6`** (FORMAT6 §6.3). -/
def spongePhase6_d3 (sh : Shape) (_x : Hdr) : VerifierProgram TreeOut :=
  if SpShapeOK_d3 sh then spongeBody_d3 else VerifierProgram.fail

end Lvm6.SP
