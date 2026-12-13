-- New for lvm6 (WP SPH): the sponge phase of `prog6` (FORMAT6 v2.5.3 §6.3): K1's caller and core
-- `spCaller6 13`, then season 1's link `ksLinkProgE2 13 10 contRows6`, the output placed on the stack
-- as WP S's `TreeOut` (the sponge slices and claims 16–45 of §6.5).
import Lvm6KProgS6
import Lvm6KMultiHead
import Lvm6FormatP17
import LvmE2VProgKS

/-!
# The sponge phase `spongePhase6`

Multi-segment (`D = 3, S = 8`) sponge caller `KB.spCaller6Multi 13`, then season 1's link
`ksLinkProgE2 13 10 contRows6`, placed on Layout A (`place17`):
* `SP`: slots 0–6 (active sub-slots `0..199` of `2^21` at offset `0`, selector `0` on `3` bits);
* `STREAM`: slot 7 (word `17x + ℓ + 2^18·7`, riding in `SP`'s spare sub-slots `224..255`);
* `Y`: slot 12 (`yIdx = 384`, 25 lanes of `2^13`);
* `X`: slot 12 from `28·2^13` (`xIdx = 3296`, 17 lanes of `2^10`, `xGrp = 5`).
-/

set_option autoImplicit false

namespace Lvm6.SP

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Lvm.E2V Finset

/-- **The continuation rows of check L3** (`B = 3,390`). -/
def contRows6 : List ℕ :=
  ((List.range (3390 - 1)).map (· + 1) ++ (List.range 31).map (7567 + 1 + ·)) ++
    (List.range 31).map (8032 + 1 + ·)

/-- What the link returns: `kchal = ρ ++ λ`, `(ρ', final)`, `vals = (Y, in, M, X)`. -/
abbrev LinkOut : Type := List E2 × (List E2 × E2) × List E2

/-- Claim 16: `sp̃(r, ϱm) = c_out` on `SP` (block `0` of `2^21`, selector `0` on `3` bits). -/
def cOut (o : K.SpOut) : StackClaim6 :=
  (fun pt ↦ eqPt (o.1 ++ o.2.2.1.ϱm ++ bitsF 0 3) pt, o.2.2.1.cout)

/-- Claim `17 + ℓ`: `Ỹ_ℓ(r) = v_ℓ` (slot 12, block `384 + ℓ` of `2^13` words). -/
def cTied (o : K.SpOut) (l : ℕ) : StackClaim6 :=
  (fun pt ↦ eqPt (o.1 ++ bitsF (384 + l) 11) pt, o.2.1.getD l 0)

/-- Claim 42: `Σ_{ℓ<25} eq(λ, ℓ)·Ỹ_ℓ(ρ') = Y`. -/
def cY (lk : LinkOut) : StackClaim6 :=
  (fun pt ↦ ∑ l ∈ range 25, eqAtF (lk.1.drop 13) l * eqPt (lk.2.1.1 ++ bitsF (384 + l) 11) pt,
    lk.2.2.getD 0 0)

/-- Claim 43: `Σ_{ℓ<25} eq(λ, ℓ)·sp̃(ρ', slot ℓ) = in` (block `0 + ℓ`). -/
def cIn (lk : LinkOut) : StackClaim6 :=
  (fun pt ↦ ∑ l ∈ range 25, eqAtF (lk.1.drop 13) l * eqPt (lk.2.1.1 ++ bitsF (0 + l) 11) pt,
    lk.2.2.getD 1 0)

/-- Claim 44: `Σ_{ℓ<17} eq(λ, ℓ)·Σ_{x<7168} eq(ρ', x)·M(x, ℓ) = M`, `M(x, ℓ)` the stream word
`17x + ℓ` (slot 7). -/
def cM (lk : LinkOut) : StackClaim6 :=
  (fun pt ↦ ∑ i ∈ range 17 ×ˢ range 7168, eqAtF (lk.1.drop 13) i.1 * eqAtF lk.2.1.1 i.2 *
      eqPt (bitsF (17 * i.2 + i.1 + 2 ^ 18 * 7) 24) pt,
    lk.2.2.getD 2 0)

/-- Claim 45: `Σ_{ℓ<17} eq(λ, ℓ)·X̃_ℓ(ρ'_{<10}) = X` (slot 12, block `3296 + ℓ` of `2^10` words). -/
def cX (lk : LinkOut) : StackClaim6 :=
  (fun pt ↦ ∑ l ∈ range 17, eqAtF (lk.1.drop 13) l *
      eqPt (lk.2.1.1.take 10 ++ bitsF (3296 + l) 14) pt,
    lk.2.2.getD 3 0)

/-- **The sponge batch's output as WP S's `TreeOut`** (FORMAT6 §6.5 order, claims 16–45). -/
def spS (o : K.SpOut) (lk : LinkOut) : TreeOut :=
  ⟨⟨o.2.2.2.pt ++ bitsF 0 3, fun z ↦ o.2.2.2.s.getD z 0⟩,
    cOut o :: ((List.range 25).map (cTied o) ++ [cY lk, cIn lk, cM lk, cX lk])⟩

/-- The shapes the sponge phase serves: a stack of `2^24` words and `P17`'s multi-segment sponge items. -/
def SpShapeOK (sh : Shape) : Prop := sh.M = 24 ∧ sh.spongePart = P17.spongePart

instance (sh : Shape) : Decidable (SpShapeOK sh) := by
  unfold SpShapeOK; infer_instance

/-- The multi-segment caller and core (`2^13` rows, `D = 3, S = 8`, 25 tied lanes), the link (`xl = 10`), the placement. -/
def spongeBody : VerifierProgram TreeOut :=
  KB.spCaller6Multi 13 >>= fun o ↦ ksLinkProgE2 13 10 contRows6 >>= fun lk ↦ pure (spS o lk)

/-- **The sponge phase of `prog6`** (FORMAT6 §6.3). -/
def spongePhase6 (sh : Shape) (_x : Hdr) : VerifierProgram TreeOut :=
  if SpShapeOK sh then spongeBody else VerifierProgram.fail

end Lvm6.SP
