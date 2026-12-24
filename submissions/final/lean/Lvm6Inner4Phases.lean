-- Milestone B3-4a (Module 1): 3-mode 4-ary `lv = 6` transcript verifier decision `FInner4`
-- (`b = 0` Leaf4 using `phiFastLeaf4G`, `b ∈ {1, 2}` Pure4 using `inner4PhiBothG`),
-- word-field-to-spec `Phi_Q` / `wireMES` equivalences, and 4-ary `walk4` log refinement
-- theorem (`VInner4Fast_refines`) to the ideal 3-mode verifier program `progInner4`.
-- ZERO `sorry`, ZERO `axiom`, ZERO legacy 3-level imports (PT-28 clean).
import Lvm6Inner4Rel
import PackedBundle0134Part1
import Lvm6PhBTyCheck

set_option autoImplicit false

namespace Lvm6.Inner4Ary.Phases

open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm.FS
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Rel
open Lvm6.V (Val replay replayP replay_eq replayP_bind pw tt keepPs)

/-! ## 1. 4-ary `NV4` transcript value projection (`NV4.val`, `valsOfNV4`) -/

/-- Project a 4-ary driver transcript entry `NV4` into the specification transcript `Lvm6.V.Val`. -/
def NV4.val (π : ByteArray) : NV4 → Val
  | .rd o w => .e (eOfBytes (((Lvm.Replay.bl π).drop o).take w))
  | .draw a => .c (Lvm.FS.chalOf a)
  | .cap4 _ _ ht leafB => .cap ht (leafB / 8)
  | .rows4 i ps leafB os =>
      .rows i ps (os.map fun o =>
        padRowOf kOfBytes (leafB / 8) (leafB / 8)
          (((Lvm.Replay.bl π).drop o).take leafB))

/-- Oldest-first specification transcript decoded from a newest-first `NV4` accumulator. -/
def valsOfNV4 (π : ByteArray) (acc : List NV4) : List Val :=
  acc.reverse.map (NV4.val π)

theorem valsOfNV4_nil (π : ByteArray) : valsOfNV4 π [] = [] := rfl

theorem valsOfNV4_cons (π : ByteArray) (e : NV4) (acc : List NV4) :
    valsOfNV4 π (e :: acc) = valsOfNV4 π acc ++ [NV4.val π e] := by
  simp [valsOfNV4]

/-- Extract the parsed `Hdr4` from a proof's mode-dispatched header (`824 B` for `b = 0`, `840 B` for `b ∈ {1, 2}`). -/
def hdr4OfProof (π : ByteArray) : Hdr4 :=
  let phiVars := if Lvm.u64At π 8 == 0 then 43 else 44
  hdrView4 phiVars (Lvm.Replay.bl (π.extract 0 (modeHdrLen4 π)))

/-! ## 2. Fast word-field `Phi_Q` evaluators (`leaf4PhiG`, `pure4PhiBothG`, `wire4EvalF`) -> `PhB.wireMES` -/

/-- Fast `γ`-batched `Leaf4` 4-matrix evaluator (`41`-var point) backed by `Lvm6.V.phiFastLeaf4G`. -/
def leaf4PhiG (γ : Lvm.FE2) (rxy : List Lvm.FE2) : Lvm.FE2 :=
  Lvm6.V.phiFastLeaf4G γ rxy

/-- Fast `γ`-batched 2-circuit `Φ_both` evaluator (`s = 0` Pure4, `s = 1` Leaf4) backed by `inner4PhiBothG`. -/
def pure4PhiBothG (s γ : Lvm.FE2) (rxy : List Lvm.FE2) : Lvm.FE2 :=
  inner4PhiBothG s γ rxy

/-- Fast 2-child `WireQ2` matrix evaluation switching Copy 0 (`isB2 = false` -> `Leaf4`, `isB2 = true` -> `Pure4`)
while Copy 1 is always `Leaf4`. -/
def wire4EvalF (isB2 : Bool) (tx ty γ : Lvm.FE2) (rxy : List Lvm.FE2) : Lvm.FE2 :=
  let s0 : Lvm.FE2 := if isB2 then 0 else 1
  Lvm6.Q2.fac0 tx ty * pure4PhiBothG s0 γ rxy + Lvm6.Q2.fac1 tx ty * leaf4PhiG γ rxy

theorem phiOk_leaf4_at (ly : Lvm.Typed.Lay) (hSL : StaticOkLeaf4At ly) :
    Lvm6.V.PhiOk Lvm6.V.phiFastLeaf4 (tiLeaf4Of ly).Q (tiLeaf4Of ly).lay := by
  have hp := Lvm6.V.phiChk_ok (Q := (tiLeaf4Of ly).Q) (lay := (tiLeaf4Of ly).lay) (P := Lvm6.V.phiPLeaf4) hSL.lay hSL.phi
  intro pt
  rw [Lvm6.V.phiFastLeaf4_eq]
  exact hp pt

theorem phiOk_pure4_at (lyL lyP : Lvm.Typed.Lay) (hSP : StaticOkPure4At lyL lyP) :
    Lvm6.V.PhiOk Lvm6.V.phiFastPure4 (tiPure4Of lyL lyP).Q (tiPure4Of lyL lyP).lay := by
  have hp := Lvm6.V.phiChk_ok (Q := (tiPure4Of lyL lyP).Q) (lay := (tiPure4Of lyL lyP).lay) (P := Lvm6.V.phiPPure4) hSP.lay hSP.phi
  intro pt
  rw [Lvm6.V.phiFastPure4_eq]
  exact hp pt

theorem phiOk_leaf4 (hSL : StaticOkLeaf4) :
    Lvm6.V.PhiOk Lvm6.V.phiFastLeaf4 tiLeaf4.Q tiLeaf4.lay :=
  phiOk_leaf4_at layLeaf4 hSL

theorem phiOk_pure4 (hSP : StaticOkPure4) :
    Lvm6.V.PhiOk Lvm6.V.phiFastPure4 tiPure4.Q tiPure4.lay :=
  phiOk_pure4_at layLeaf4 layPure4 hSP

private theorem toE2_phiOk_pt {Q : Lvm.Loop.Program} {lay : Lvm.Typed.Lay}
    {ev : List Lvm.FE2 → Lvm.FE2} (htab : Lvm6.V.PhiOk ev Q lay)
    (a0 a1 : Lvm.FE2) (rxy : List Lvm.FE2) :
    Lvm.FE2.toE2 (ev ([a0, a1] ++ rxy)) =
      Lvm6.Ty.PhiQE Q lay ([Lvm.FE2.toE2 a0, Lvm.FE2.toE2 a1] ++ rxy.map Lvm.FE2.toE2) := by
  rw [htab, Lvm6.Ty.PhiQE, show ([Lvm.FE2.toE2 a0, Lvm.FE2.toE2 a1] ++ rxy.map Lvm.FE2.toE2) =
    ([a0, a1] ++ rxy).map Lvm.FE2.toE2 from by simp, Lvm6.V.map_tofE2_toE2]

theorem toE2_leaf4PhiG_at (ly : Lvm.Typed.Lay) (hSL : StaticOkLeaf4At ly)
    (γ : Lvm.FE2) (rxy : List Lvm.FE2) :
    Lvm.FE2.toE2 (leaf4PhiG γ rxy) =
      Lvm6.PhB.phiG4E (tiLeaf4Of ly).Q (tiLeaf4Of ly).lay (Lvm.FE2.toE2 γ) (rxy.map Lvm.FE2.toE2) := by
  have hok := phiOk_leaf4_at ly hSL
  unfold leaf4PhiG Lvm6.PhB.phiG4E
  rw [Lvm6.V.phiFastLeaf4G_eq]
  simp only [Lvm.FE2.toE2_add, Lvm.FE2.fe2_mul_eq]
  rw [toE2_phiOk_pt hok 0 0 rxy, toE2_phiOk_pt hok 1 0 rxy,
      toE2_phiOk_pt hok 0 1 rxy, toE2_phiOk_pt hok 1 1 rxy,
      Lvm.FE2.toE2_zero, Lvm.FE2.toE2_one]

theorem toE2_pure4PhiG_at (lyL lyP : Lvm.Typed.Lay) (hSP : StaticOkPure4At lyL lyP)
    (γ : Lvm.FE2) (rxy : List Lvm.FE2) :
    Lvm.FE2.toE2 (Lvm6.V.phiFastPure4G γ rxy) =
      Lvm6.PhB.phiG4E (tiPure4Of lyL lyP).Q (tiPure4Of lyL lyP).lay (Lvm.FE2.toE2 γ) (rxy.map Lvm.FE2.toE2) := by
  have hok := phiOk_pure4_at lyL lyP hSP
  unfold Lvm6.PhB.phiG4E
  rw [Lvm6.V.phiFastPure4G_eq]
  simp only [Lvm.FE2.toE2_add, Lvm.FE2.fe2_mul_eq]
  rw [toE2_phiOk_pt hok 0 0 rxy, toE2_phiOk_pt hok 1 0 rxy,
      toE2_phiOk_pt hok 0 1 rxy, toE2_phiOk_pt hok 1 1 rxy,
      Lvm.FE2.toE2_zero, Lvm.FE2.toE2_one]

theorem toE2_leaf4PhiG (hSL : StaticOkLeaf4) (γ : Lvm.FE2) (rxy : List Lvm.FE2) :
    Lvm.FE2.toE2 (leaf4PhiG γ rxy) =
      Lvm6.PhB.phiG4E tiLeaf4.Q tiLeaf4.lay (Lvm.FE2.toE2 γ) (rxy.map Lvm.FE2.toE2) :=
  toE2_leaf4PhiG_at layLeaf4 hSL γ rxy

theorem toE2_pure4PhiBothG_at (lyL lyP : Lvm.Typed.Lay)
    (hSL : StaticOkLeaf4At lyL) (hSP : StaticOkPure4At lyL lyP)
    (s γ : Lvm.FE2) (rxy : List Lvm.FE2) :
    Lvm.FE2.toE2 (pure4PhiBothG s γ rxy) =
      (1 + Lvm.FE2.toE2 s) * Lvm6.PhB.phiG4E (tiPure4Of lyL lyP).Q (tiPure4Of lyL lyP).lay
          (Lvm.FE2.toE2 γ) (rxy.map Lvm.FE2.toE2) +
      Lvm.FE2.toE2 s * Lvm6.PhB.phiG4E (tiLeaf4Of lyL).Q (tiLeaf4Of lyL).lay
          (Lvm.FE2.toE2 γ) (rxy.map Lvm.FE2.toE2) := by
  unfold pure4PhiBothG inner4PhiBothG
  simp only [Lvm.FE2.toE2_add, Lvm.FE2.fe2_mul_eq, Lvm.FE2.toE2_one]
  rw [toE2_pure4PhiG_at lyL lyP hSP γ rxy, show Lvm6.V.phiFastLeaf4G γ rxy = leaf4PhiG γ rxy from rfl,
      toE2_leaf4PhiG_at lyL hSL γ rxy]

theorem toE2_pure4PhiBothG (hSL : StaticOkLeaf4) (hSP : StaticOkPure4)
    (s γ : Lvm.FE2) (rxy : List Lvm.FE2) :
    Lvm.FE2.toE2 (pure4PhiBothG s γ rxy) =
      (1 + Lvm.FE2.toE2 s) * Lvm6.PhB.phiG4E tiPure4.Q tiPure4.lay (Lvm.FE2.toE2 γ) (rxy.map Lvm.FE2.toE2) +
      Lvm.FE2.toE2 s * Lvm6.PhB.phiG4E tiLeaf4.Q tiLeaf4.lay (Lvm.FE2.toE2 γ) (rxy.map Lvm.FE2.toE2) :=
  toE2_pure4PhiBothG_at layLeaf4 layPure4 hSL hSP s γ rxy

private theorem toE2_fac0 (a b : Lvm.FE2) :
    Lvm.FE2.toE2 (Lvm6.Q2.fac0 a b) = Lvm6.Q2.fac0 (Lvm.FE2.toE2 a) (Lvm.FE2.toE2 b) := by
  simp [Lvm6.Q2.fac0, Lvm.FE2.toE2_add, Lvm.FE2.fe2_mul_eq, Lvm.FE2.toE2_one]

private theorem toE2_fac1 (a b : Lvm.FE2) :
    Lvm.FE2.toE2 (Lvm6.Q2.fac1 a b) = Lvm6.Q2.fac1 (Lvm.FE2.toE2 a) (Lvm.FE2.toE2 b) := by
  simp [Lvm6.Q2.fac1, Lvm.FE2.fe2_mul_eq]

theorem toE2_wire4EvalF_step2_at (lyL lyP : Lvm.Typed.Lay)
    (hSL : StaticOkLeaf4At lyL) (hSP : StaticOkPure4At lyL lyP)
    (tx ty γ : Lvm.FE2) (rx ry : List Lvm.FE2) (hrx : rx.length = 20) (hry : ry.length = 21) :
    Lvm.FE2.toE2 (wire4EvalF false tx ty γ (rx ++ ry)) =
      Lvm6.PhB.wireMES (Lvm6.Q2.entsTwo (Lvm6.Ty.entsE (tiLeaf4Of lyL).Q (tiLeaf4Of lyL).lay)
          (Lvm6.Ty.entsE (tiLeaf4Of lyL).Q (tiLeaf4Of lyL).lay))
        21 (Lvm.FE2.toE2 γ) (rx.map Lvm.FE2.toE2 ++ [Lvm.FE2.toE2 tx]) (ry.map Lvm.FE2.toE2 ++ [Lvm.FE2.toE2 ty]) := by
  have h2e : (1 : E2) + 1 = 0 := by decide
  rw [Lvm6.PhB.wireMES_Two_eq_phiG4E (tiLeaf4Of lyL).Q (tiLeaf4Of lyL).lay (tiLeaf4Of lyL).Q (tiLeaf4Of lyL).lay
    hSL.lay hSL.lay (Lvm.FE2.toE2 γ) (rx.map Lvm.FE2.toE2) (ry.map Lvm.FE2.toE2) (Lvm.FE2.toE2 tx) (Lvm.FE2.toE2 ty)
    (by simp [hrx]) (by simp [hry])]
  unfold wire4EvalF
  simp only [Bool.false_eq_true, ↓reduceIte, Lvm.FE2.toE2_add, Lvm.FE2.fe2_mul_eq, toE2_fac0, toE2_fac1]
  rw [toE2_pure4PhiBothG_at lyL lyP hSL hSP 1 γ (rx ++ ry), toE2_leaf4PhiG_at lyL hSL γ (rx ++ ry),
      Lvm.FE2.toE2_one, h2e, zero_mul, zero_add, one_mul, List.map_append]

theorem toE2_wire4EvalF_rec_at (lyL lyP : Lvm.Typed.Lay)
    (hSL : StaticOkLeaf4At lyL) (hSP : StaticOkPure4At lyL lyP)
    (tx ty γ : Lvm.FE2) (rx ry : List Lvm.FE2) (hrx : rx.length = 20) (hry : ry.length = 21) :
    Lvm.FE2.toE2 (wire4EvalF true tx ty γ (rx ++ ry)) =
      Lvm6.PhB.wireMES (Lvm6.Q2.entsTwo (Lvm6.Ty.entsE (tiPure4Of lyL lyP).Q (tiPure4Of lyL lyP).lay)
          (Lvm6.Ty.entsE (tiLeaf4Of lyL).Q (tiLeaf4Of lyL).lay))
        21 (Lvm.FE2.toE2 γ) (rx.map Lvm.FE2.toE2 ++ [Lvm.FE2.toE2 tx]) (ry.map Lvm.FE2.toE2 ++ [Lvm.FE2.toE2 ty]) := by
  rw [Lvm6.PhB.wireMES_Two_eq_phiG4E (tiPure4Of lyL lyP).Q (tiPure4Of lyL lyP).lay (tiLeaf4Of lyL).Q (tiLeaf4Of lyL).lay
    hSP.lay hSL.lay (Lvm.FE2.toE2 γ) (rx.map Lvm.FE2.toE2) (ry.map Lvm.FE2.toE2) (Lvm.FE2.toE2 tx) (Lvm.FE2.toE2 ty)
    (by simp [hrx]) (by simp [hry])]
  unfold wire4EvalF
  simp only [↓reduceIte, Lvm.FE2.toE2_add, Lvm.FE2.fe2_mul_eq, toE2_fac0, toE2_fac1]
  rw [toE2_pure4PhiBothG_at lyL lyP hSL hSP 0 γ (rx ++ ry), toE2_leaf4PhiG_at lyL hSL γ (rx ++ ry),
      Lvm.FE2.toE2_zero, add_zero, one_mul, zero_mul, add_zero, List.map_append]

/-- Step-2 (`b = 1`, `isB2 = false`): `wire4EvalF` computes `PhB.wireMES` of `Leaf4 ⊕ Leaf4`. -/
theorem toE2_wire4EvalF_step2 (hSL : StaticOkLeaf4) (hSP : StaticOkPure4)
    (tx ty γ : Lvm.FE2) (rx ry : List Lvm.FE2) (hrx : rx.length = 20) (hry : ry.length = 21) :
    Lvm.FE2.toE2 (wire4EvalF false tx ty γ (rx ++ ry)) =
      Lvm6.PhB.wireMES (Lvm6.Q2.entsTwo (Lvm6.Ty.entsE tiLeaf4.Q tiLeaf4.lay) (Lvm6.Ty.entsE tiLeaf4.Q tiLeaf4.lay))
        21 (Lvm.FE2.toE2 γ) (rx.map Lvm.FE2.toE2 ++ [Lvm.FE2.toE2 tx]) (ry.map Lvm.FE2.toE2 ++ [Lvm.FE2.toE2 ty]) :=
  toE2_wire4EvalF_step2_at layLeaf4 layPure4 hSL hSP tx ty γ rx ry hrx hry

/-- Steps-3..15 (`b = 2`, `isB2 = true`): `wire4EvalF` computes `PhB.wireMES` of `Pure4 ⊕ Leaf4`. -/
theorem toE2_wire4EvalF_rec (hSL : StaticOkLeaf4) (hSP : StaticOkPure4)
    (tx ty γ : Lvm.FE2) (rx ry : List Lvm.FE2) (hrx : rx.length = 20) (hry : ry.length = 21) :
    Lvm.FE2.toE2 (wire4EvalF true tx ty γ (rx ++ ry)) =
      Lvm6.PhB.wireMES (Lvm6.Q2.entsTwo (Lvm6.Ty.entsE tiPure4.Q tiPure4.lay)
          (Lvm6.Ty.entsE tiLeaf4.Q tiLeaf4.lay))
        21 (Lvm.FE2.toE2 γ) (rx.map Lvm.FE2.toE2 ++ [Lvm.FE2.toE2 tx]) (ry.map Lvm.FE2.toE2 ++ [Lvm.FE2.toE2 ty]) :=
  toE2_wire4EvalF_rec_at layLeaf4 layPure4 hSL hSP tx ty γ rx ry hrx hry

/-! ## 3. Ideal 3-Mode Verifier Program `progInner4` & Fast Executable Twin Combinators `VF4` -/

/-- Phase bundle for the ideal 3-mode `VInner4` verifier program:
* Mode `b = 0` (`Leaf4`): `commitLeaf` -> `treeLeaf` -> `ringLeaf` -> `openLeaf`;
* Mode `b = 1` (Step-2 `Pure4`, `isB2 = false`): `commitPure` -> `spongePure false` -> `typedPure false` -> `ringPure` -> `openPure`;
* Mode `b = 2` (Steps-3..15 `Pure4`, `isB2 = true`): `commitPure` -> `spongePure true` -> `typedPure true` -> `ringPure` -> `openPure`. -/
structure Inner4Phases where
  commitLeaf : VerifierProgram (List StackClaim6)
  treeLeaf   : Hdr4 → VerifierProgram (SliceClaim × List StackClaim6)
  ringLeaf   : SliceClaim → List StackClaim6 → VerifierProgram StackClaim6
  openLeaf   : StackClaim6 → VerifierProgram Bool
  commitPure : VerifierProgram (List StackClaim6)
  spongePure : Bool → Hdr4 → VerifierProgram (SliceClaim × List StackClaim6)
  typedPure  : Bool → Hdr4 → VerifierProgram (List StackClaim6)
  ringPure   : SliceClaim → List StackClaim6 → VerifierProgram StackClaim6
  openPure   : StackClaim6 → VerifierProgram Bool

/-- Ideal 3-mode `VInner4` verifier program dispatched by mode `b ∈ {0, 1, 2}`. -/
def progInner4 (Φ : Inner4Phases) : ℕ → Hdr4 → VerifierProgram Bool
  | 0, x =>
      Φ.commitLeaf >>= fun c0 =>
      Φ.treeLeaf x >>= fun t =>
      Φ.ringLeaf t.1 (c0 ++ t.2) >>= fun cl =>
      Φ.openLeaf cl
  | 1, x =>
      Φ.commitPure >>= fun c0 =>
      Φ.spongePure false x >>= fun s =>
      Φ.typedPure false x >>= fun ty =>
      Φ.ringPure s.1 (c0 ++ s.2 ++ ty) >>= fun cl =>
      Φ.openPure cl
  | 2, x =>
      Φ.commitPure >>= fun c0 =>
      Φ.spongePure true x >>= fun s =>
      Φ.typedPure true x >>= fun ty =>
      Φ.ringPure s.1 (c0 ++ s.2 ++ ty) >>= fun cl =>
      Φ.openPure cl
  | _, _ => .fail

/-- Ideal 3-mode transcript decision `FInner4Spec`: replays `progInner4 Φ b hdr` on `valsOfNV4 π acc`. -/
def FInner4Spec (Φ : Inner4Phases) (π : ByteArray) (acc : List NV4) : Bool :=
  replay (progInner4 Φ (Lvm.u64At π 8) (hdr4OfProof π)) (valsOfNV4 π acc)

/-- Executable 4-ary phase twin parsing an oldest-first `List NV4` slice over proof `π`. -/
abbrev VF4 (α : Type) : Type := ByteArray → List NV4 → Option (α × List NV4)

def VF4.pure {α : Type} (a : α) : VF4 α := fun _ tr => some (a, tr)

def VF4.bind {α β : Type} (f : VF4 α) (g : α → VF4 β) : VF4 β := fun π tr =>
  (f π tr).bind fun r => g r.1 π r.2

def VF4.guard {α : Type} (c : Bool) (f : VF4 α) : VF4 α := fun π tr =>
  if c then f π tr else none

/-- Specification-to-executable twin relation over 4-ary transcripts (`NV4`). -/
def Twin4 {α β : Type} (R : α → β → Prop) (p : VerifierProgram α) (fp : VF4 β) : Prop :=
  ∀ π tr, match replayP p (tr.map (NV4.val π)), fp π tr with
    | none, none => True
    | some (a, r1), some (b, r2) => R a b ∧ r1 = r2.map (NV4.val π)
    | _, _ => False

theorem twin4_pure {α β : Type} {R : α → β → Prop} {a : α} {b : β} (h : R a b) :
    Twin4 R (VerifierProgram.ret a) (VF4.pure b) := fun _ _ => ⟨h, rfl⟩

theorem twin4_bind {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop}
    {p : VerifierProgram α} {fp : VF4 β} {g : α → VerifierProgram γ} {fg : β → VF4 δ}
    (hp : Twin4 R p fp) (hg : ∀ a b, R a b → Twin4 S (g a) (fg b)) :
    Twin4 S (p >>= g) (VF4.bind fp fg) := fun π tr => by
  have h1 := hp π tr
  change match replayP (p.bind g) (tr.map (NV4.val π)), (fp π tr).bind fun r => fg r.1 π r.2 with
    | none, none => True
    | some (a, r1), some (b, r2) => S a b ∧ r1 = r2.map (NV4.val π)
    | _, _ => False
  rw [replayP_bind]
  cases hre : replayP p (tr.map (NV4.val π)) <;> cases hfe : fp π tr
  · trivial
  · rw [hre, hfe] at h1; exact False.elim h1
  · rw [hre, hfe] at h1; exact False.elim h1
  · rename_i r1 r2
    rw [hre, hfe] at h1
    obtain ⟨hR, hrest⟩ := h1
    simp only [Option.bind_some, hrest]
    exact hg r1.1 r2.1 hR π r2.2

private theorem replayP_fail_bind {α : Type} (f : Unit → VerifierProgram α) (tr : List Val) :
    replayP (VerifierProgram.fail >>= f) tr = none := by
  change replayP (VerifierProgram.fail.bind f) tr = none
  rw [replayP_bind]
  cases tr <;> rfl

theorem twin4_guard {α β : Type} {R : α → β → Prop} {c : Prop} [Decidable c] {cb : Bool}
    (hc : c ↔ cb = true) {p : VerifierProgram α} {fp : VF4 β} (hp : c → Twin4 R p fp) :
    Twin4 R (VerifierProgram.require c >>= fun _ => p) (VF4.guard cb fp) := fun π tr => by
  by_cases h : c
  · have hcb : cb = true := hc.1 h
    simp only [VerifierProgram.require, h, ↓reduceIte, VF4.guard, hcb]
    exact hp h π tr
  · have hcb : cb = false := Bool.eq_false_iff.mpr fun ht => h (hc.2 ht)
    simp only [VerifierProgram.require, h, ↓reduceIte, VF4.guard, hcb, Bool.false_eq_true, replayP_fail_bind]

/-- Run a Boolean `VF4` twin on a newest-first `NV4` transcript, requiring full consumption. -/
def runVF4 (fp : VF4 Bool) (π : ByteArray) (acc : List NV4) : Bool :=
  match fp π acc.reverse with
  | some (b, []) => b
  | _ => false

theorem runVF4_eq_replay {p : VerifierProgram Bool} {fp : VF4 Bool}
    (ht : Twin4 Eq p fp) (π : ByteArray) (acc : List NV4) :
    runVF4 fp π acc = replay p (valsOfNV4 π acc) := by
  unfold runVF4 valsOfNV4
  rw [replay_eq]
  have h := ht π acc.reverse
  cases hre : replayP p (acc.reverse.map (NV4.val π)) <;> cases hfe : fp π acc.reverse
  · rfl
  · rw [hre, hfe] at h; exact False.elim h
  · rw [hre, hfe] at h; exact False.elim h
  · rename_i r1 r2
    rw [hre, hfe] at h
    rcases r1 with ⟨b1, t1⟩
    rcases r2 with ⟨b2, t2⟩
    obtain ⟨heq, hrest⟩ := h
    subst heq
    cases t2 with
    | nil => simp [hrest]
    | cons _ _ => simp [hrest]

/-- **Executable 3-mode `VInner4` transcript decision `FInner4`**:
dispatches `b = 0` (`Leaf4` via `fLeaf`, backed by `leaf4PhiG` / `phiFastLeaf4G`) and
`b ∈ {1, 2}` (`Pure4` via `fPure (b == 2)`, backed by `pure4PhiBothG` / `inner4PhiBothG` / `wire4EvalF`). -/
def FInner4 (fLeaf : Hdr4 → VF4 Bool) (fPure : Bool → Hdr4 → VF4 Bool)
    (π : ByteArray) (acc : List NV4) : Bool :=
  let b := Lvm.u64At π 8
  let x := hdr4OfProof π
  if b == 0 then runVF4 (fLeaf x) π acc
  else if b == 1 then runVF4 (fPure false x) π acc
  else if b == 2 then runVF4 (fPure true x) π acc
  else false

/-- **`FInner4` equals `FInner4Spec Φ`** whenever `fLeaf` twins mode `0` and `fPure` twins modes `1, 2`. -/
theorem FInner4_eq_spec {Φ : Inner4Phases} {fLeaf : Hdr4 → VF4 Bool} {fPure : Bool → Hdr4 → VF4 Bool}
    (hLeaf : ∀ x, Twin4 Eq (progInner4 Φ 0 x) (fLeaf x))
    (hStep2 : ∀ x, Twin4 Eq (progInner4 Φ 1 x) (fPure false x))
    (hRec : ∀ x, Twin4 Eq (progInner4 Φ 2 x) (fPure true x))
    (π : ByteArray) (acc : List NV4) :
    FInner4 fLeaf fPure π acc = FInner4Spec Φ π acc := by
  unfold FInner4 FInner4Spec
  generalize Lvm.u64At π 8 = b
  match b with
  | 0 => exact runVF4_eq_replay (hLeaf (hdr4OfProof π)) π acc
  | 1 => exact runVF4_eq_replay (hStep2 (hdr4OfProof π)) π acc
  | 2 => exact runVF4_eq_replay (hRec (hdr4OfProof π)) π acc
  | n + 3 =>
    have h0 : (n + 3 == 0) = false := beq_false_of_ne (by omega)
    have h1 : (n + 3 == 1) = false := beq_false_of_ne (by omega)
    have h2 : (n + 3 == 2) = false := beq_false_of_ne (by omega)
    simp [h0, h1, h2, progInner4]

private theorem replayP_bind' {α β : Type} (p : VerifierProgram α) (f : α → VerifierProgram β) (tr : List Val) :
    replayP (p >>= f) tr = (replayP p tr).bind fun r => replayP (f r.1) r.2 :=
  replayP_bind p f tr

/-- Decompose a mode-`0` (`Leaf4`) transcript replay into its 4 sequential phases. -/
theorem replay_progInner4_leaf {Φ : Inner4Phases} {x : Hdr4} {tr : List Val}
    (h : replay (progInner4 Φ 0 x) tr = true) :
    ∃ c0 r1 t r2 cl r3,
      replayP Φ.commitLeaf tr = some (c0, r1) ∧
      replayP (Φ.treeLeaf x) r1 = some (t, r2) ∧
      replayP (Φ.ringLeaf t.1 (c0 ++ t.2)) r2 = some (cl, r3) ∧
      replayP (Φ.openLeaf cl) r3 = some (true, []) := by
  rw [replay_eq] at h
  cases hfin : replayP (progInner4 Φ 0 x) tr with
  | none => rw [hfin] at h; simp at h
  | some pr =>
    rw [hfin] at h
    rcases pr with ⟨b, rest⟩
    cases rest with
    | cons _ _ => simp at h
    | nil =>
      simp only at h; subst h
      unfold progInner4 at hfin
      simp only [replayP_bind', Option.bind_eq_some_iff] at hfin
      rcases hfin with ⟨⟨c0, r1⟩, h1, ⟨t, r2⟩, h2, ⟨cl, r3⟩, h3, h4⟩
      exact ⟨c0, r1, t, r2, cl, r3, h1, h2, h3, h4⟩

/-- Decompose a mode-`1` or mode-`2` (`Pure4`, `isB2 = false/true`) transcript replay into its 5 sequential phases. -/
theorem replay_progInner4_pure {Φ : Inner4Phases} {isB2 : Bool} {x : Hdr4} {tr : List Val}
    (h : replay (progInner4 Φ (if isB2 then 2 else 1) x) tr = true) :
    ∃ c0 r1 s r2 ty r3 cl r4,
      replayP Φ.commitPure tr = some (c0, r1) ∧
      replayP (Φ.spongePure isB2 x) r1 = some (s, r2) ∧
      replayP (Φ.typedPure isB2 x) r2 = some (ty, r3) ∧
      replayP (Φ.ringPure s.1 (c0 ++ s.2 ++ ty)) r3 = some (cl, r4) ∧
      replayP (Φ.openPure cl) r4 = some (true, []) := by
  have hp : progInner4 Φ (if isB2 then 2 else 1) x =
      (Φ.commitPure >>= fun c0 => Φ.spongePure isB2 x >>= fun s =>
        Φ.typedPure isB2 x >>= fun ty => Φ.ringPure s.1 (c0 ++ s.2 ++ ty) >>= fun cl => Φ.openPure cl) := by
    cases isB2 <;> rfl
  rw [hp, replay_eq] at h
  cases hfin : replayP (Φ.commitPure >>= fun c0 => Φ.spongePure isB2 x >>= fun s =>
        Φ.typedPure isB2 x >>= fun ty => Φ.ringPure s.1 (c0 ++ s.2 ++ ty) >>= fun cl => Φ.openPure cl) tr with
  | none => rw [hfin] at h; simp at h
  | some pr =>
    rw [hfin] at h
    rcases pr with ⟨b, rest⟩
    cases rest with
    | cons _ _ => simp at h
    | nil =>
      simp only at h; subst h
      simp only [replayP_bind', Option.bind_eq_some_iff] at hfin
      rcases hfin with ⟨⟨c0, r1⟩, h1, ⟨s, r2⟩, h2, ⟨ty, r3⟩, h3, ⟨cl, r4⟩, h4, h5⟩
      exact ⟨c0, r1, s, r2, ty, r3, cl, r4, h1, h2, h3, h4, h5⟩

/-! ## 4. 4-ary `walk4` Cryptographic Binding & Refinement (`VInner4Fast_refines`) -/

/-- Cryptographic binding of an entire opened 4-ary `lv = 6` batch `(ps, os)` in log `L`:
each `(p, o)` pair has its `lb`-byte leaf hashed in `L` to `d₀` and uniquely walked down
via `walkDown4` from the committed cap root `top` matching `capHit4`. -/
def Open4Bound (L : Log) (π : ByteArray) (co ht lv lb : ℕ) (ps os : List ℕ) : Prop :=
  ps.length = os.length ∧
  ∀ k, k < ps.length →
    let p := ps.getD k 0
    let o := os.getD k 0
    lb ≤ π.size - o ∧
    ∃ d₀ top : Digest,
      L.find? (fun e => decide (e.1 = π.extract o (o + lb))) = some (π.extract o (o + lb), d₀) ∧
      capHit4 π co ht lv p top = true ∧
      walkDown4 L ((ht - lv) / 2) top ((p % 2 ^ ht) % 4 ^ ((ht - lv) / 2)) = some d₀

/-- Every accepting `openN4W` run under `¬ FullBad4 L` cryptographically binds every opened leaf
to its committed 4-ary `lv = 6` cap via `walkDown4`. -/
theorem openN4W_runLog_binds {L : Log} (hb : ¬ FullBad4 L) (π : ByteArray) (co ht lv lb : ℕ) :
    ∀ (ps : List ℕ) (off : ℕ) (k : ℕ → List ℕ → OProg Bool),
      (openN4W π co ht lv lb ps off k).runLog L = some true →
      ∃ off' os, Open4Bound L π co ht lv lb ps os ∧ (k off' os).runLog L = some true
  | [], off, k, hrun => ⟨off, [], ⟨rfl, fun k hk => absurd hk (Nat.not_lt_zero k)⟩, hrun⟩
  | p :: ps, off, k, hrun => by
    unfold openN4W at hrun
    split at hrun
    · simp [OProg.runLog] at hrun
    · rename_i hsz
      have hle : lb ≤ π.size - off := Nat.le_of_not_lt hsz
      simp only [OProg.runLog] at hrun
      cases hf : L.find? (fun e => decide (e.1 = π.extract off (off + lb))) with
      | none => simp [hf] at hrun
      | some e =>
        rw [hf] at hrun
        have heq : e.1 = π.extract off (off + lb) := by
          have h1 := List.find?_some hf; simpa using h1
        have hfe : L.find? (fun e => decide (e.1 = π.extract off (off + lb))) =
            some (π.extract off (off + lb), e.2) := by
          rcases e with ⟨q, a⟩; simp only at heq; subst heq; exact hf
        obtain ⟨top, off', hwalk, hk1⟩ := climbN4W_runLog_binds hb π ((ht - lv) / 2) e.2 (p % 2 ^ ht) (off + lb) _ hrun
        split at hk1
        · rename_i hcap
          obtain ⟨off'', os, ⟨hlen, hbd⟩, hk2⟩ := openN4W_runLog_binds hb π co ht lv lb ps off' _ hk1
          refine ⟨off'', off :: os, ⟨by simp [hlen], fun idx hidx => ?_⟩, hk2⟩
          cases idx with
          | zero => exact ⟨hle, e.2, top, hfe, hcap, hwalk⟩
          | succ j => exact hbd j (by simp at hidx; omega)
        · simp [OProg.runLog] at hk1

/-- Transcript invariant maintained by `walk4` under `¬ FullBad4 L`:
every `.rows4` entry in `ns.acc` is cryptographically bound by `Open4Bound`, and every `.draw a`
entry was returned by an oracle query in `L`. -/
def Acc4Bound (L : Log) (π : ByteArray) (ns : NS4) : Prop :=
  (∀ i ps lb os, NV4.rows4 i ps lb os ∈ ns.acc →
    ∃ co ht lv, ns.caps[i]? = some (co, ht, lv, lb) ∧ Open4Bound L π co ht lv lb ps os) ∧
  (∀ a, NV4.draw a ∈ ns.acc → ∃ q, (q, a) ∈ L ∧ q.size ≤ queryCap)

private theorem acc4Bound_push_rd {L : Log} {π : ByteArray} {ns : NS4} (h : Acc4Bound L π ns)
    (off' : ℕ) (buf' : ByteArray) (o w : ℕ) :
    Acc4Bound L π { ns with off := off', buf := buf', acc := .rd o w :: ns.acc } :=
  ⟨fun i ps lb os hm => by
     simp only [List.mem_cons, reduceCtorEq, false_or] at hm
     exact h.1 i ps lb os hm,
   fun a hm => by
     simp only [List.mem_cons, reduceCtorEq, false_or] at hm
     exact h.2 a hm⟩

private theorem acc4Bound_push_draw {L : Log} {π : ByteArray} {ns : NS4} (h : Acc4Bound L π ns)
    {q : ByteArray} {a : Digest} (hq : (q, a) ∈ L) (hcap : q.size ≤ queryCap) (ps' : List ℕ) :
    Acc4Bound L π { ns with st := a, buf := ByteArray.empty, ps := ps', acc := .draw a :: ns.acc } :=
  ⟨fun i ps lb os hm => by
     simp only [List.mem_cons, reduceCtorEq, false_or] at hm
     exact h.1 i ps lb os hm,
   fun a' hm => by
     simp only [List.mem_cons, NV4.draw.injEq] at hm
     rcases hm with rfl | hm
     · exact ⟨q, hq, hcap⟩
     · exact h.2 a' hm⟩

private theorem acc4Bound_push_cap {L : Log} {π : ByteArray} {ns : NS4} (h : Acc4Bound L π ns)
    (off' : ℕ) (st' : Digest) (i co ht lv lb : ℕ) :
    Acc4Bound L π { ns with off := off', st := st', buf := ByteArray.empty,
                            caps := ns.caps ++ [(co, ht, lv, lb)],
                            acc := .cap4 i co ht lb :: ns.acc } :=
  ⟨fun i' ps lb' os hm => by
     simp only [List.mem_cons, reduceCtorEq, false_or] at hm
     obtain ⟨co', ht', lv', hc, hb⟩ := h.1 i' ps lb' os hm
     have hlt : i' < ns.caps.length := by
       by_contra hge
       rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hc
       cases hc
     exact ⟨co', ht', lv', by rw [List.getElem?_append_left hlt]; exact hc, hb⟩,
   fun a hm => by
     simp only [List.mem_cons, reduceCtorEq, false_or] at hm
     exact h.2 a hm⟩

private theorem absorbCapChunks4_runLog {L : Log} (π : ByteArray) :
    ∀ (rem : ℕ) (st : Digest) (off : ℕ) (k : Digest → ℕ → OProg Bool),
      (absorbCapChunks4 π rem st off k).runLog L = some true →
      ∃ st' off', (k st' off').runLog L = some true
  | 0, st, off, k, hrun => ⟨st, off, hrun⟩
  | rem + 1, st, off, k, hrun => by
    unfold absorbCapChunks4 at hrun
    dsimp only at hrun
    split at hrun
    · simp [OProg.runLog] at hrun
    · simp only [OProg.runLog] at hrun
      cases hf : L.find? (fun e => decide (e.1 = capChunkQuery4 st (π.extract off (off + 32 * capChunkRoots4)))) with
      | none => simp [hf] at hrun
      | some e =>
        rw [hf] at hrun
        exact absorbCapChunks4_runLog π rem e.2 (off + 32 * capChunkRoots4) k hrun

private theorem digestBytes_size (d : Digest) : (Lvm.digestBytes d).size = 32 := by
  simp [Lvm.digestBytes, ByteArray.size]

private theorem posRest4_runLog {L : Log} (π : ByteArray) (ht : ℕ) :
    ∀ (cs : List ℕ) (ns : NS4) (k : NS4 → OProg Bool),
      Acc4Bound L π ns →
      (posRest4 π ht cs ns k).runLog L = some true →
      ∃ ns', Acc4Bound L π ns' ∧ (k ns').runLog L = some true
  | [], ns, k, hacc, hrun => ⟨ns, hacc, hrun⟩
  | c :: cs, ns, k, hacc, hrun => by
    unfold posRest4 at hrun
    split at hrun
    · rename_i hcap
      simp only [OProg.runLog] at hrun
      cases hf : L.find? (fun e => decide (e.1 = Lvm.digestBytes ns.st ++ ns.buf)) with
      | none => simp [hf] at hrun
      | some e =>
        rw [hf] at hrun; simp only [Option.bind_some] at hrun
        have heq : e.1 = Lvm.digestBytes ns.st ++ ns.buf := by
          have h1 := List.find?_some hf; simpa using h1
        have hmem : (Lvm.digestBytes ns.st ++ ns.buf, e.2) ∈ L := by
          have := List.mem_of_find?_eq_some hf
          rcases e with ⟨q, a⟩; simp only at heq; subst heq; exact this
        have hqsz : (Lvm.digestBytes ns.st ++ ns.buf).size ≤ queryCap := by
          rw [ByteArray.size_append, digestBytes_size]
          exact hcap
        exact posRest4_runLog π ht cs _ k (acc4Bound_push_draw hacc hmem hqsz _) hrun
    · simp [OProg.runLog] at hrun

private theorem rdStep4_runLog {L : Log} (π : ByteArray) (w : ℕ) (ns : NS4) (k : NS4 → OProg Bool)
    (hacc : Acc4Bound L π ns) (hrun : (rdStep4 π w ns k).runLog L = some true) :
    ∃ ns', Acc4Bound L π ns' ∧ (k ns').runLog L = some true := by
  unfold rdStep4 at hrun
  split at hrun
  · simp [OProg.runLog] at hrun
  · exact ⟨_, acc4Bound_push_rd hacc _ _ _ _, hrun⟩

private theorem drawStep4_runLog {L : Log} (π : ByteArray) (chk : ℕ → Bool) (upd : List ℕ → ℕ → List ℕ)
    (ns : NS4) (k : NS4 → OProg Bool) (hacc : Acc4Bound L π ns)
    (hrun : (drawStep4 chk upd ns k).runLog L = some true) :
    ∃ ns', Acc4Bound L π ns' ∧ (k ns').runLog L = some true := by
  unfold drawStep4 at hrun
  split at hrun
  · rename_i hcap
    simp only [OProg.runLog] at hrun
    cases hf : L.find? (fun e => decide (e.1 = Lvm.digestBytes ns.st ++ ns.buf)) with
    | none => simp [hf] at hrun
    | some e =>
      rw [hf] at hrun; simp only [Option.bind_some] at hrun
      split at hrun
      · have heq : e.1 = Lvm.digestBytes ns.st ++ ns.buf := by
          have h1 := List.find?_some hf; simpa using h1
        have hmem : (Lvm.digestBytes ns.st ++ ns.buf, e.2) ∈ L := by
          have := List.mem_of_find?_eq_some hf
          rcases e with ⟨q, a⟩; simp only at heq; subst heq; exact this
        have hqsz : (Lvm.digestBytes ns.st ++ ns.buf).size ≤ queryCap := by
          rw [ByteArray.size_append, digestBytes_size]
          exact hcap
        exact ⟨_, acc4Bound_push_draw hacc hmem hqsz _, hrun⟩
      · simp [OProg.runLog] at hrun
  · simp [OProg.runLog] at hrun

private theorem repStep4_runLog {L : Log} (π : ByteArray) (f : NStep4)
    (hf : ∀ ns k, Acc4Bound L π ns → (f ns k).runLog L = some true →
      ∃ ns', Acc4Bound L π ns' ∧ (k ns').runLog L = some true) :
    ∀ (m : ℕ) (ns : NS4) (k : NS4 → OProg Bool),
      Acc4Bound L π ns → (repStep4 f m ns k).runLog L = some true →
      ∃ ns', Acc4Bound L π ns' ∧ (k ns').runLog L = some true
  | 0, ns, _k, hacc, hrun => ⟨ns, hacc, hrun⟩
  | m + 1, ns, k, hacc, hrun => by
    unfold repStep4 at hrun
    obtain ⟨ns1, hacc1, hrun1⟩ := hf ns _ hacc hrun
    exact repStep4_runLog π f hf m ns1 k hacc1 hrun1

private theorem stepItem4_runLog {L : Log} (hb : ¬ FullBad4 L) (π : ByteArray) (levs : List Lev4)
    (it : Item4) (ns : NS4) (k : NS4 → OProg Bool) (hacc : Acc4Bound L π ns)
    (hrun : (stepItem4 π levs it ns k).runLog L = some true) :
    ∃ ns', Acc4Bound L π ns' ∧ (k ns').runLog L = some true := by
  cases it with
  | E m => exact repStep4_runLog π (rdStep4 π 16) (rdStep4_runLog π 16) m ns k hacc hrun
  | K m => exact repStep4_runLog π (rdStep4 π 8) (rdStep4_runLog π 8) m ns k hacc hrun
  | cap4 i =>
    unfold stepItem4 at hrun; dsimp only at hrun
    split at hrun
    · simp [OProg.runLog] at hrun
    · obtain ⟨st', off', hk⟩ := absorbCapChunks4_runLog π capChunkCount4 ns.st ns.off _ hrun
      exact ⟨_, acc4Bound_push_cap hacc off' st' i ns.off _ _ _, hk⟩
  | G g =>
    unfold stepItem4 at hrun
    obtain ⟨ns1, hacc1, hrun1⟩ := rdStep4_runLog π 8 ns _ hacc hrun
    exact drawStep4_runLog π (pw g) keepPs ns1 k hacc1 hrun1
  | D m => exact repStep4_runLog π (drawStep4 tt keepPs) (drawStep4_runLog π tt keepPs) m ns k hacc hrun
  | B => exact drawStep4_runLog π tt keepPs ns k hacc hrun
  | pos i g =>
    unfold stepItem4 at hrun; dsimp only at hrun
    have hacc0 : Acc4Bound L π { ns with ps := [] } := hacc
    obtain ⟨ns1, hacc1, hrun1⟩ := rdStep4_runLog π 8 { ns with ps := [] } _ hacc0 hrun
    obtain ⟨ns2, hacc2, hrun2⟩ := drawStep4_runLog π (pw g) _ ns1 _ hacc1 hrun1
    exact posRest4_runLog π _ _ ns2 k hacc2 hrun2
  | open4 i =>
    unfold stepItem4 at hrun; dsimp only at hrun
    cases hc : ns.caps[i]? with
    | none => rw [hc] at hrun; simp [OProg.runLog] at hrun
    | some c =>
      rw [hc] at hrun
      rcases c with ⟨co, ht, lv, lb⟩
      dsimp only at hrun
      split at hrun
      · rename_i hok
        obtain ⟨_, hht, hlv, hlb⟩ := hok
        obtain ⟨off', os, hbd, hk⟩ := openN4W_runLog_binds hb π co ht lv lb ns.ps ns.off _ hrun
        refine ⟨_, ⟨fun i' ps' lb' os' hm => ?_, fun a hm => ?_⟩, hk⟩
        · simp only [List.mem_cons, NV4.rows4.injEq] at hm
          rcases hm with ⟨rfl, rfl, rfl, rfl⟩ | hm
          · exact ⟨co, ht, lv, hc, hbd⟩
          · exact hacc.1 i' ps' lb' os' hm
        · simp only [List.mem_cons, reduceCtorEq, false_or] at hm
          exact hacc.2 a hm
      · simp [OProg.runLog] at hrun

/-- **Soundness of `walk4` under `¬ FullBad4 L`**: any accepting walk yields a final state `nsFin`
satisfying `Acc4Bound` (all opened 4-ary leaves cryptographically bound, all draws in `L`) and
accepted by the continuation `k`. -/
theorem walk4_runLog_sound {L : Log} (hb : ¬ FullBad4 L) (π : ByteArray) (levs : List Lev4) :
    ∀ (s : List Item4) (ns : NS4) (k : NS4 → OProg Bool),
      Acc4Bound L π ns →
      (walk4 π levs s ns k).runLog L = some true →
      ∃ nsFin, Acc4Bound L π nsFin ∧ (k nsFin).runLog L = some true
  | [], ns, _k, hacc, hrun => ⟨ns, hacc, hrun⟩
  | it :: r, ns, k, hacc, hrun => by
    unfold walk4 at hrun
    obtain ⟨ns1, hacc1, hrun1⟩ := stepItem4_runLog hb π levs it ns _ hacc hrun
    exact walk4_runLog_sound hb π levs r ns1 k hacc1 hrun1

/-- **Top-level 3-mode `VInner4Fast` refinement theorem**:
whenever `VInner4Fast (guardGate4 (FInner4 fLeaf fPure)) vk c π` accepts on a collision-free
4-ary log (`¬ FullBad4 L`) and `(fLeaf, fPure)` twin the ideal 3-mode program `progInner4 Φ`,
we obtain:
1. All static startup guards (`StaticOkLeaf4 ∧ StaticOkPure4 ∧ fast2LOkLeaf4 ∧ fast2LOkPure4`),
2. Header binding (`hdrOkWith4 = true`) and mode `b ∈ {0, 1, 2}`,
3. A final bound 4-ary transcript `nsFin` (`Acc4Bound L π nsFin`, `π.size ≤ nsFin.off`) whose
   decoded transcript `valsOfNV4 π nsFin.acc` replays `progInner4 Φ b (hdr4OfProof π)` to `true`! -/
theorem VInner4Fast_refines {Φ : Inner4Phases} {fLeaf : Hdr4 → VF4 Bool} {fPure : Bool → Hdr4 → VF4 Bool}
    (hLeaf : ∀ x, Twin4 Eq (progInner4 Φ 0 x) (fLeaf x))
    (hStep2 : ∀ x, Twin4 Eq (progInner4 Φ 1 x) (fPure false x))
    (hRec : ∀ x, Twin4 Eq (progInner4 Φ 2 x) (fPure true x))
    {L : Log} {vk c : Digest} {π : Proof} (hb : ¬ FullBad4 L)
    (hacc : (VInner4Fast (guardGate4 (FInner4 fLeaf fPure)) vk c π).runLog L = some true) :
    StaticOkLeaf4 ∧ StaticOkPure4 ∧
    Lvm6.V.fast2LOkLeaf4 = true ∧ Lvm6.V.fast2LOkPure4 = true ∧
    hdrOkWith4 leafStmt nodeStmt (2 ^ 17) vk c (π.extract 0 (modeHdrLen4 π)) = true ∧
    (Lvm.u64At π 8 = 0 ∨ Lvm.u64At π 8 = 1 ∨ Lvm.u64At π 8 = 2) ∧
    ∃ nsFin, Acc4Bound L π nsFin ∧ π.size ≤ nsFin.off ∧
      replay (progInner4 Φ (Lvm.u64At π 8) (hdr4OfProof π)) (valsOfNV4 π nsFin.acc) = true := by
  obtain ⟨h16, hsz, hhdr, hmode, hgd⟩ := VInner4Fast_guardGate_accept hacc
  obtain ⟨hSL, hSP, hF2L, hF2P⟩ := guardInner4All_ok hgd
  refine ⟨hSL, hSP, hF2L, hF2P, hhdr, hmode, ?_⟩
  unfold VInner4Fast at hacc
  dsimp only at hacc
  have hmlEq : (if (Lvm.u64At π 8 == 0) = true then hdrLen4 43 else hdrLen4 44) = modeHdrLen4 π := rfl
  rw [ite_eq_right (Nat.not_lt.mpr h16), hmlEq, ite_eq_right (Nat.not_lt.mpr hsz), hhdr] at hacc
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, OProg.runLog] at hacc
  cases hq0 : L.find? (fun e => decide (e.1 = ⟨q0Inner4.toArray⟩)) with
  | none => rw [hq0] at hacc; simp at hacc
  | some e0 =>
    rw [hq0] at hacc; simp only [Option.bind_some] at hacc
    cases hst : L.find? (fun e => decide (e.1 = Lvm.digestBytes e0.2 ++ π.extract 0 (modeHdrLen4 π))) with
    | none => rw [hst] at hacc; simp at hacc
    | some e1 =>
      rw [hst] at hacc; simp only [Option.bind_some] at hacc
      have hacc0 : Acc4Bound L π ⟨modeHdrLen4 π, ByteArray.empty, e1.2, [], [], []⟩ :=
        ⟨fun _ _ _ _ hm => by simp at hm, fun _ hm => by simp at hm⟩
      have hfin : ∀ nsFin : NS4,
          (OProg.ret (guardGate4 (FInner4 fLeaf fPure) π nsFin.acc && decide (π.size ≤ nsFin.off))).runLog L = some true →
          π.size ≤ nsFin.off ∧ replay (progInner4 Φ (Lvm.u64At π 8) (hdr4OfProof π)) (valsOfNV4 π nsFin.acc) = true := by
        intro nsFin hr
        simp only [OProg.runLog, Option.some.injEq, Bool.and_eq_true, decide_eq_true_eq, guardGate4] at hr
        refine ⟨hr.2, ?_⟩
        have hF := hr.1.2
        rwa [FInner4_eq_spec hLeaf hStep2 hRec] at hF
      rcases hmode with hb0 | hb1 | hb2
      · have h0 : (Lvm.u64At π 8 == 0) = true := by simp [hb0]
        rw [ite_eq_left h0] at hacc
        obtain ⟨nsFin, hbd, hr⟩ := walk4_runLog_sound hb π PLeaf4_t8.levels schedLeaf4_t8 _ _ hacc0 hacc
        obtain ⟨hoff, hrep⟩ := hfin nsFin hr
        exact ⟨nsFin, hbd, hoff, hrep⟩
      · have h0 : (Lvm.u64At π 8 == 0) = false := by simp [hb1]
        have h12 : (Lvm.u64At π 8 == 1 || Lvm.u64At π 8 == 2) = true := by simp [hb1]
        rw [ite_eq_right (by simp [h0]), ite_eq_left h12] at hacc
        obtain ⟨nsFin, hbd, hr⟩ := walk4_runLog_sound hb π levsPure4_t7 schedPure4_t7 _ _ hacc0 hacc
        obtain ⟨hoff, hrep⟩ := hfin nsFin hr
        exact ⟨nsFin, hbd, hoff, hrep⟩
      · have h0 : (Lvm.u64At π 8 == 0) = false := by simp [hb2]
        have h12 : (Lvm.u64At π 8 == 1 || Lvm.u64At π 8 == 2) = true := by simp [hb2]
        rw [ite_eq_right (by simp [h0]), ite_eq_left h12] at hacc
        obtain ⟨nsFin, hbd, hr⟩ := walk4_runLog_sound hb π levsPure4_t7 schedPure4_t7 _ _ hacc0 hacc
        obtain ⟨hoff, hrep⟩ := hfin nsFin hr
        exact ⟨nsFin, hbd, hoff, hrep⟩

end Lvm6.Inner4Ary.Phases
