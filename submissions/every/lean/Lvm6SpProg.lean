-- M-s2 (S4 package WP2, `directions/M-x2/DESIGN.md`): the sponge phase's program and placement at `D = 6, S = 4`,
-- next to `Lvm6SpProg`/`Lvm6PlaceSp` (`D = 3, S = 8`, `place17`). The caller and core are `KB.spCaller6Multi 12`,
-- the link and the claims are `Lvm6PlaceSp`'s placement forms at `place17s4`.
import Lvm6NodeBK
import Lvm6PlaceSp
import Lvm6KMultiHead
import Lvm6QKStmt
import Lvm6S4Shape

/-!
# The S4 sponge phase `spongePhase6`

Multi-segment (`D = 6, S = 4`, `κ_s = 12`) sponge caller `KB.spCaller6Multi 12`, then season 1's link
`ksLinkProgE2 12 10 contRows6`, placed by `place17s4` (24 lanes):
* `SP`: the `2^20` selector block at `2^21` (selector `2` on `2` bits), active sub-slots `0..99`;
* `Y`: lanes `640 + ℓ` of `2^12` words (`2^21 + 128·2^12`);
* the stream word `17x + ℓ` at `39·2^16`;
* `X`: lanes `2464 + ℓ` of `2^10` words (`2^21 + 104·2^12`);
* the link's continuation rows at `B = 2,930`, `K₁ = 3,471`, `K₂ = 3,936`.
Claims 16 (`cOut`) and 43 (`cIn`) are `Lvm6SpProg`'s (the selector and `SP`'s lanes do not move).
-/

set_option autoImplicit false

namespace Lvm6.SP

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Lvm.E2V Finset

/-- The continuation rows of check L3 at S4 (`B = 2,930`, `K₁ = 3,471`, `K₂ = 3,936`). -/
def contRows6 : List ℕ :=
  ((List.range (Lvm6.nodeB - 1)).map (· + 1) ++ (List.range 31).map (3471 + 1 + ·)) ++
    (List.range 31).map (3936 + 1 + ·)

/-- Claim `17 + ℓ`: `Ỹ_ℓ(r) = v_ℓ` (block `640 + ℓ` of `2^12` words). -/
def cTied (o : K.SpOut) (l : ℕ) : StackClaim6 :=
  (fun pt ↦ eqPt (o.1 ++ bitsF (640 + l) 10) pt, o.2.1.getD l 0)

/-- Claim 42: `Σ_{ℓ<25} eq(λ, ℓ)·Ỹ_ℓ(ρ') = Y`. -/
def cY (lk : LinkOut) : StackClaim6 :=
  (fun pt ↦ ∑ l ∈ range 25, eqAtF (lk.1.drop 12) l * eqPt (lk.2.1.1 ++ bitsF (640 + l) 10) pt,
    lk.2.2.getD 0 0)

/-- Claim 44: `Σ_{ℓ<17} eq(λ, ℓ)·Σ_{x<3072} eq(ρ', x)·M(x, ℓ) = M`, `M(x, ℓ)` the stream word `17x + ℓ` (at
`39·2^16`). -/
def cM (lk : LinkOut) : StackClaim6 :=
  (fun pt ↦ ∑ i ∈ range 17 ×ˢ range 3072, eqAtF (lk.1.drop 12) i.1 * eqAtF lk.2.1.1 i.2 *
      eqPt (bitsF (17 * i.2 + i.1 + 2 ^ 16 * 39) 22) pt,
    lk.2.2.getD 2 0)

/-- Claim 45: `Σ_{ℓ<17} eq(λ, ℓ)·X̃_ℓ(ρ'_{<10}) = X` (block `2464 + ℓ` of `2^10` words). -/
def cX (lk : LinkOut) : StackClaim6 :=
  (fun pt ↦ ∑ l ∈ range 17, eqAtF (lk.1.drop 12) l *
      eqPt (lk.2.1.1.take 10 ++ bitsF (2464 + l) 12) pt,
    lk.2.2.getD 3 0)

/-- **The S4 sponge batch's output as WP S's `TreeOut`** (claims 16–45, FORMAT6 §6.5 order). -/
def spS (o : K.SpOut) (lk : LinkOut) : TreeOut :=
  ⟨⟨o.2.2.2.pt ++ bitsF 2 2, fun z ↦ o.2.2.2.s.getD z 0⟩,
    cOut o :: ((List.range 25).map (cTied o) ++ [cY lk, cIn lk, cM lk, cX lk])⟩

/-- The shapes the S4 sponge phase serves: a stack of `2^22` words and the S4 multi-segment sponge items. -/
def SpShapeOK (sh : Shape) : Prop := sh.M = 22 ∧ sh.spongePart = KB.spItemsB 12 ++ QK.linkItems 12

instance (sh : Shape) : Decidable (SpShapeOK sh) := by
  unfold SpShapeOK; infer_instance

/-- The S4 core items are WP1's §6.3 schedule `V.s63coreMultiS4` (a shape whose `spongeCore` is it serves
`spongePhase6`). -/
theorem coreItemsB_s63 : KB.coreItemsB 12 = V.s63coreMultiS4 := by decide +kernel

/-- The S4 caller and core (`2^12` rows, `D = 6, S = 4`, 25 tied lanes), the link (`xl = 10`), the placement. -/
def spongeBody : VerifierProgram TreeOut :=
  KB.spCaller6Multi 12 >>= fun o ↦ ksLinkProgE2 12 10 contRows6 >>= fun lk ↦ pure (spS o lk)

/-- **The S4 sponge phase** (FORMAT6 §6.3 at `D = 6, S = 4`). -/
def spongePhase6 (sh : Shape) (_x : Hdr) : VerifierProgram TreeOut :=
  if SpShapeOK sh then spongeBody else VerifierProgram.fail

/-! ## The placement record's forms (`Lvm6PlaceSp`) at `place17s4` -/

/-- The S4 sponge body over a placement record. -/
def spongeBodyP (pl : Place) : VerifierProgram TreeOut :=
  KB.spCaller6Multi pl.yLog >>= fun o ↦ ksLinkProgE2 pl.yLog pl.xLog (contRowsP pl) >>= fun lk ↦
    pure (spSP pl o lk)

theorem contRows6_eq : contRows6 = contRowsP place17s4 := rfl
theorem cOut_eq : cOut = cOutP place17s4 := rfl
theorem cTied_eq : cTied = cTiedP place17s4 := rfl
theorem cY_eq : cY = cYP place17s4 := rfl
theorem cIn_eq : cIn = cInP place17s4 := rfl
theorem cM_eq : cM = cMP place17s4 := rfl
theorem cX_eq : cX = cXP place17s4 := rfl
theorem spS_eq : spS = spSP place17s4 := rfl
theorem spongeBody_eq : spongeBody = spongeBodyP place17s4 := rfl

/-- **The `P17` constants** the sponge claims read (S4: before, `yIdx 736`, `45·2^16`, `xIdx 2848`, `B = 2,934`). -/
theorem place17_sp : place17.spSel = 2 ∧ place17.spSelBits = 2 ∧ place17.yIdx = 640 ∧
    place17.spIdx = 512 ∧ place17.M - place17.yLog = 10 ∧ place17.recOff = 2 ^ 16 * 39 ∧ place17.M = 22 ∧
    place17.xLog = 10 ∧ place17.xIdx = 2464 ∧ place17.M - place17.xLog = 12 ∧ place17.yLog = 12 ∧
    contRowsP place17 = ((List.range (Lvm6.nodeB - 1)).map (· + 1) ++ (List.range 31).map (3471 + 1 + ·)) ++
      (List.range 31).map (3936 + 1 + ·) := by
  refine ⟨by decide, rfl, by decide, by decide, rfl, by decide, rfl, rfl, by decide, rfl, rfl, rfl⟩

/-- **The sponge phase serves `P17`** (`spongePhase6 P17` runs the body). -/
theorem spShapeOK_P17 : SpShapeOK P17 := by decide +kernel

end Lvm6.SP
