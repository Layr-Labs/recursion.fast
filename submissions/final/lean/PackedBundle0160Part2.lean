import Lvm6MbProg
import Lvm6VMulB
import LvmQSigLeaf
import PackedBundle0149

section ScopeLvm6TyProg
-- New for lvm6 Y1 (2026-11-22): the typed phases at `E = GF(2^128)` (zerocheck, wiring, A23),
-- re-parameterised from season 1's S2GT/S2GL (`LvmE2TProg`, `LvmS2GLMid`): one `E` relation per slot (two `K`
-- coordinates, no `ω`), `Φ_Q` in 43 variables, claims at `E` (no re/im split); and the frozen
-- statement `TypedSpecEStmt` (docs/lvm6/stages/Y1-typed.md §2.1). Definitions only; proofs in `Lvm6Ty*`.

/-!
# The typed phases at `E2` (definitions and the frozen statement)

Season 1's typed phases were already at `E2` with a nonce per challenge (S2GT, `typedSpecT`). Three `E3` residues
are removed here (A1 Q1):
* **The relation** (`relE`, `WiringRelE`): `Q`'s `E` cells are two-limb `E2` twin rows, so the relation at a slot
  is one `E2` equation `A·B + C = 0` on the coordinate-`0` matrices of `entsT` (`matZT Q lay m`, `m < 4`); S1's
  `E3 ⊗_K E2` product `mulY3` and the batching challenge `ω` are gone. A program without `E3` rows
  (`NoE3`) has no other entries, so `WiringRelE` is then S1's relation (`Lvm6TyZero.wiringRelE_iff`).
* **`Φ_Q`** (`PhiQE`) is the sparse extension of the four matrices in `phiVarsE = 2 + 20 + 21 = 43` variables
  (matrix in 2 bits, then `x`, then `y`); A23 draws `κ ∈ E2^2`.
* **The claims** are `E2` claims (`Lvm6.Mb.ClaimE`), one per region (`S_flat` and `σ′` on `C_rec`, `com` and `KS`
  on `C_main`).

The order on the wire (FORMAT6-T-typed.md §1): `τ` (20 groups `G(1)`), 20 equality-mode rounds (`E(2)`, `G(2)`),
`A, B, C`; `γ` (`G(2)`), 21 rounds (`E(2)`, `G(2)`), four matrix and four region values; `κ` (2 groups `G(1)`),
`h` (44 scalars), `t` (`G(6)`).
-/

set_option autoImplicit false

namespace Lvm6.Ty

open Lvm.Loop Lvm.Typed Lvm.E2V LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.EndToEnd.Front
open Lvm6.Mb (ClaimE kG)
open scoped ENNReal

/-! ## Proof-of-work bits (`g = ⌈log₂(8c/7)⌉`, PARAM §1) -/

/-- `τ_i`: numerator 1. -/
abbrev gTau : ℕ := 1
/-- Zerocheck rounds: numerator 3 (as S1; the proof needs 2, the equality factor peeled). -/
abbrev gZero : ℕ := 2
/-- `γ`: numerator 2 (three values). -/
abbrev gGamma : ℕ := 2
/-- Wiring and relayout rounds: numerator 2. -/
abbrev gWire : ℕ := 2
/-- `κ_j`: numerator 1. -/
abbrev gKappa : ℕ := 1
/-- A23's `t`: numerator `phiVarsE = 43`. -/
abbrev gT : ℕ := 6

/-! ## The typed instance -/

/-- **A typed instance at `E2`** (season 1's `TInst` without the statement's public values, which the phases take
as an argument): the program, its layout, and where the regions live. -/
structure TInst6 where
  /-- The program. -/
  Q : Program
  /-- Its typed layout. -/
  lay : Lay
  /-- The `C_main` word of a committed word. -/
  comW : ℕ → ℕ
  /-- The `C_main` word of a `KS` alias word. -/
  ksW : ℕ → ℕ
  /-- The `C_rec` word of an `S_flat` word. -/
  sflatW : ℕ → ℕ
  /-- The `C_rec` word of a `σ′` word. -/
  sigmaW : ℕ → ℕ
  /-- The `QLT` words (public). -/
  qltV : ℕ → Lvm.FK

namespace TInst6

variable (Ti : TInst6)

/-- The source of word `y`. -/
def src? (y : ℕ) : Option YSrc :=
  (Ti.lay.yregs.find? fun r ↦ decide (r.base ≤ y ∧ y < r.base + 2 ^ r.log)).map (·.src)

/-- Cell `n` of commitment `rec` (`C_rec` if `rec`, else `C_main`; `0` past it). -/
def comCell (L : Lvm.M3.Lay) (qm : Column L.nuMain) (qr : Column L.nuRec) (rec : Bool) (n : ℕ) : K :=
  if rec then (if h : n < 2 ^ L.nuRec then qr.values[n] else 0)
  else (if h : n < 2 ^ L.nuMain then qm.values[n] else 0)

/-- **A candidate pair's words**: committed and `KS` words from `C_main`, `S_flat` and `σ′` from `C_rec`, `PUB`
from the public words `pw`, `QLT`, the constant `1`. -/
def zOf (L : Lvm.M3.Lay) (pw : ℕ → Lvm.FK) (qm : Column L.nuMain) (qr : Column L.nuRec) (y : ℕ) : Lvm.FK :=
  match Ti.src? y with
  | some .com => Lvm.FK.ofBF64 (comCell L qm qr false (Ti.comW y))
  | some .ks => Lvm.FK.ofBF64 (comCell L qm qr false (Ti.ksW y))
  | some .sflat => Lvm.FK.ofBF64 (comCell L qm qr true (Ti.sflatW y))
  | some .sigma => Lvm.FK.ofBF64 (comCell L qm qr true (Ti.sigmaW y))
  | some .pub => pw y
  | some .qlt => Ti.qltV y
  | some .one => 1
  | none => 0

/-- **The instance check**: the layout is one of `Q`, and its word `1` lies in a `one` region. -/
def Ok : Prop := Ti.lay.Ok Ti.Q ∧ Ti.src? Ti.lay.one = some .one

/-- **The region maps land in the commitments.** -/
def MapsFit (L : Lvm.M3.Lay) : Prop :=
  ∀ y, match Ti.src? y with
    | some .com => Ti.comW y < 2 ^ L.nuMain
    | some .ks => Ti.ksW y < 2 ^ L.nuMain
    | some .sflat => Ti.sflatW y < 2 ^ L.nuRec
    | some .sigma => Ti.sigmaW y < 2 ^ L.nuRec
    | _ => True

end TInst6

/-- The `C_rec` window's log size: 16 at Strike 2B (`C_rec = ⟨16, 45·2^16⟩`, `2^16` words). -/
abbrev relayRounds : ℕ := 16

/-! ## The relation at `E2` and `Φ_Q` -/

/-- **The relation at slot `x`**: `A·B + C` in `E2`, `A = M_0 z`, `B = M_1 z`, `C = M_2 z + M_3 z` (the
coordinate-`0` matrices of `entsT`). -/
def relE (Q : Program) (lay : Lay) (z : ℕ → Lvm.FK) (x : ℕ) : Lvm.FE2 :=
  matZT Q lay 0 z x * matZT Q lay 1 z x + (matZT Q lay 2 z x + matZT Q lay 3 z x)

/-- **The wiring relation at `E2`**: the relation vanishes at every slot. -/
def WiringRelE (Q : Program) (lay : Lay) (z : ℕ → Lvm.FK) : Prop := ∀ x, relE Q lay z x = 0

/-- `Q` has no `E3` row: every entry's coefficient is in `K` (the static condition under which `WiringRelE` is
season 1's relation). -/
def NoE3 (Q : Program) (lay : Lay) : Prop := ∀ e ∈ entsX Q lay, e.c.c₁ = 0 ∧ e.c.c₂ = 0

/-- The selector bits of `Φ_Q` at `E2`: four matrices. -/
abbrev selBitsE : ℕ := 2

/-- **`Φ_Q`'s variables at `E2`**: `2 + 20 + 21 = 43`. -/
abbrev phiVarsE : ℕ := selBitsE + xVars + yVars

/-- The four matrices' entries at `E2` (the coordinate-`0` entries of `entsT`). -/
def entsE (Q : Program) (lay : Lay) : List EntT := (entsT Q lay).filter fun e ↦ decide (e.o < 4)

/-- An entry's index on `Φ_Q`'s cube at `E2`: matrix (2 bits), slot, word. -/
def EntT.idxE (e : EntT) : ℕ := e.o + 4 * (e.x + 2 ^ xVars * e.y)

/-- **`Φ_Q` executably at `E2`**, at a point of `phiVarsE` coordinates. -/
def PhiQFE (Q : Program) (lay : Lay) (pt : List Lvm.FE2) : Lvm.FE2 :=
  (entsE Q lay).foldr (fun e acc ↦ e.c * eqWT pt (EntT.idxE e) + acc) 0

/-- **`Φ_Q` over `E2`** (A23's `Φ` at v6, 43 variables). -/
def PhiQE (Q : Program) (lay : Lay) (pt : List E2) : E2 := Lvm.FE2.toE2 (PhiQFE Q lay (pt.map ofE2))

/-! ## Region sums and the executable part of `z̃` -/

/-- `Σ_{regions of a source in S} Σ_{y in the region} f(y)`. -/
def regSumW {α : Type} [Add α] [Zero α] (Ti : TInst6) (S : YSrc → Bool) (f : ℕ → α) : α :=
  (Ti.lay.yregs.map fun reg ↦ if S reg.src then
    ((List.range (2 ^ reg.log)).map fun i ↦ f (reg.base + i)).sum else 0).sum

/-- `Σ eq(r, y)·f(y)` over the regions of a source in `S`, at `E2`. -/
def regSumT (Ti : TInst6) (S : YSrc → Bool) (f : ℕ → E2) (r : List E2) : E2 :=
  regSumW Ti S fun y ↦ eqAtF r y * f y

/-- **The executable part of `z̃(r_y)`**: `PUB`, `QLT`, `1`. -/
def virtE (Ti : TInst6) (pw : ℕ → Lvm.FK) (ry : List E2) : E2 :=
  regSumT Ti (fun s ↦ s == .pub) (fun y ↦ kG (pw y)) ry +
    regSumT Ti (fun s ↦ s == .qlt) (fun y ↦ kG (Ti.qltV y)) ry +
    regSumT Ti (fun s ↦ s == .one) (fun _ ↦ 1) ry

/-! ## The phases -/

/-- **Zerocheck at `E2`**: `τ` (20 ground coordinates), 20 equality-mode rounds from `0` (degree 2 after the peeled
factor), `A, B, C` at `r_x`, the final claim `A·B + C`. Returns `(r_x, [A, B, C])`. -/
def zeroProgE : VerifierProgram (List E2 × List E2) :=
  e2Samples gTau xVars >>= fun τ ↦ sumcheckE2 gZero 0 3 (τ.map some) >>= fun rf ↦ e2Reads 3 >>= fun v ↦
    VerifierProgram.require (rf.2 = v.getD 0 0 * v.getD 1 0 + v.getD 2 0) >>= fun _ ↦ pure (rf.1, v)

/-- The wiring's start: `A + γ·B + γ²·C`. -/
def wBatchE (γ : E2) (v : List E2) : E2 := v.getD 0 0 + γ * v.getD 1 0 + γ ^ 2 * v.getD 2 0

/-- The wiring's batch of the four matrix values: `v_A + γ·v_B + γ²·(v_D + v_W)`. -/
def wGE (γ : E2) (vs : List E2) : E2 := vs.getD 0 0 + γ * vs.getD 1 0 + γ ^ 2 * (vs.getD 2 0 + vs.getD 3 0)

/-- **Wiring at `E2`**: `γ`; 21 rounds of degree 2; four matrix values, four region values (committed, `S_flat`,
`σ′`, `KS`); the final claim against `wGE γ vs · z̃(r_y)`. Returns `(r_y, matrix values, region values)`. -/
def wireProgE (Ti : TInst6) (pw : ℕ → Lvm.FK) (v : List E2) : VerifierProgram (List E2 × List E2 × List E2) :=
  e2Sample gGamma >>= fun γ ↦ sumcheckE2 gWire (wBatchE γ v) 3 (List.replicate yVars none) >>= fun rf ↦
    e2Reads 4 >>= fun vs ↦ e2Reads 4 >>= fun rv ↦
      VerifierProgram.require (rf.2 = wGE γ vs * (sumF rv + virtE Ti pw rf.1)) >>= fun _ ↦ pure (rf.1, vs, rv)

/-- A23's line from `a` to `b`. -/
def lineE (a b : List E2) (t : E2) : List E2 := List.zipWith (fun x y ↦ x + t * (x + y)) a b

/-- The line polynomial's value. -/
def hEvalE (hs : List E2) (t : E2) : E2 := hs.foldr (fun c acc ↦ c + t * acc) 0

/-- `y_own(κ) = Σ_o eq(κ, o)·v_o` over the four matrix values. -/
def yOwnE (vs κ : List E2) : E2 := dotF (eqKernelF κ) vs

/-- **A23 at `Φ_Q` in 43 variables**: `κ` (2 ground coordinates), `h` (44 scalars), `t`; the checks. -/
def accProgE (Q : Program) (lay : Lay) (yIn : E2) (a rxy vs : List E2) : VerifierProgram Unit :=
  e2Samples gKappa selBitsE >>= fun κ ↦ e2Reads (phiVarsE + 1) >>= fun hs ↦ e2Sample gT >>= fun t ↦
    VerifierProgram.require (hEvalE hs 0 = yIn ∧ hEvalE hs 1 = yOwnE vs κ ∧
      PhiQE Q lay (lineE a (κ ++ rxy) t) = hEvalE hs t)

/-! ## The claims -/

/-- **A region claim at `E2`**: `Σ_{y, src y = s} eq(r, y)·q[w(y)] = v`, the weight on the commitment's cube. -/
def regClaimE (Ti : TInst6) (s : YSrc) (w : ℕ → ℕ) (r : List E2) (v : E2) : ClaimE :=
  (fun X ↦ regSumT Ti (fun s' ↦ s' == s) (fun y ↦ eqAtF X (w y)) r, v)

/-- The claims the typed phases hand the opening: on `C_rec`, on `C_main`. -/
abbrev OpenClaimsE : Type := List ClaimE × List ClaimE

/-- **The typed claims at `E2`**: on `C_rec` the `S_flat` and `σ′` region claims; on `C_main` the committed block's
and the `KS` aliases' region claims. -/
def typedClaimsE (Ti : TInst6) (ry rv : List E2) : OpenClaimsE :=
  ([regClaimE Ti .sflat Ti.sflatW ry (rv.getD 1 0), regClaimE Ti .sigma Ti.sigmaW ry (rv.getD 2 0)],
    [regClaimE Ti .com Ti.comW ry (rv.getD 0 0), regClaimE Ti .ks Ti.ksW ry (rv.getD 3 0)])

/-- **The typed phases at `E2`**: zerocheck, wiring, A23 at `Φ_Q` (the incoming accumulator `acc`); the four
region claims. -/
@[irreducible] noncomputable def typedProgE (Ti : TInst6) (_L : Lvm.M3.Lay) (pw : ℕ → Lvm.FK)
    (acc : List E2 × E2) : VerifierProgram OpenClaimsE :=
  zeroProgE >>= fun z ↦ wireProgE Ti pw z.2 >>= fun w ↦
    accProgE Ti.Q Ti.lay acc.2 acc.1 (z.1 ++ w.1) w.2.1 >>= fun _ ↦
      pure (typedClaimsE Ti w.1 w.2.2)

/-! ## The relation, the accumulator, the errors -/

/-- **The typed half of a good pair at `E2`**: the relation at `E2` on the candidate's words. -/
def TGoodE (Ti : TInst6) (L : Lvm.M3.Lay) (pw : ℕ → Lvm.FK)
    (p : Column L.nuMain × Column L.nuRec) : Prop :=
  WiringRelE Ti.Q Ti.lay (Ti.zOf L pw p.1 p.2)

/-- **The incoming accumulator holds at `Φ_Q`** (43 variables). -/
def AccOkE (Ti : TInst6) (acc : List E2 × E2) : Prop := PhiQE Ti.Q Ti.lay acc.1 = acc.2

/-- `εI = 25·2^-133`, every group's cap (PARAM §1). -/
noncomputable def εI : ℝ≥0∞ := 25 * (2 : ℝ≥0∞)⁻¹ ^ 133

end Lvm6.Ty

end ScopeLvm6TyProg

section ScopeLvm6MbSample
-- New for lvm6 Y1 (2026-11-22): merged module (build cost: one import load), parts:
--   Lvm6EqKernel: `eq_kernel` and `dot` over any field (copies of `LvmE2VGkrBase`'s generic lemmas,
--   Lvm6MbSample: the multi-draw grinding rule at `E2`, written once: averages over `n` challenges,

section

/-!
# `eq_kernel` over a field

`eqKernelF_length`, `eqKernelF_getD` (the kernel lists the equality weights), `dotF_eq`, `dot_eqKernelF`: verbatim
from `LvmE2VGkrBase` (namespace `Lvm6` here).
-/

set_option autoImplicit false

namespace Lvm6

open Lvm.E2V Finset

section

variable {F : Type} [Field F]

theorem eqKernelF_append (pt : List F) (r : F) :
    eqKernelF (pt ++ [r]) = (eqKernelF pt).map (· * (1 + r)) ++ (eqKernelF pt).map (· * r) := by
  unfold eqKernelF
  rw [List.foldl_concat]

theorem eqKernelF_length : ∀ pt : List F, (eqKernelF pt).length = 2 ^ pt.length := by
  intro pt
  induction pt using List.reverseRecOn with
  | nil => rfl
  | append_singleton pt r ih =>
    rw [eqKernelF_append, List.length_append, List.length_map, List.length_map, ih,
      List.length_append, List.length_singleton, pow_succ]
    ring

theorem getD_map_mulF (l : List F) (c : F) (w : ℕ) :
    (l.map (· * c)).getD w 0 = l.getD w 0 * c := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[w]? <;> simp

/-- **`eq_kernel` lists the equality weights.** -/
theorem eqKernelF_getD : ∀ (pt : List F) (w : ℕ),
    (eqKernelF pt).getD w 0 = if w < 2 ^ pt.length then eqAtF pt w else 0 := by
  intro pt
  induction pt using List.reverseRecOn with
  | nil =>
    intro w
    rcases w with _ | w
    · rfl
    · simp [eqKernelF, List.getD_eq_getElem?_getD]
  | append_singleton pt r ih =>
    intro w
    have hlen := eqKernelF_length pt
    rw [eqKernelF_append, List.length_append, List.length_singleton, eqAtF_append]
    by_cases hw : w < 2 ^ pt.length
    · rw [List.getD_append _ _ _ _ (by simpa [hlen] using hw), getD_map_mulF, ih,
        ite_eq_left hw, ite_eq_left (by rw [pow_succ]; omega), Nat.div_eq_of_lt hw]
      simp [eqAtF]
    · rw [List.getD_append_right _ _ _ _ (by simp [hlen]; omega), List.length_map, hlen,
        getD_map_mulF, ih]
      by_cases hw2 : w < 2 ^ (pt.length + 1)
      · have hq : w / 2 ^ pt.length = 1 :=
          Nat.div_eq_of_lt_le (by rw [pow_succ] at hw2; omega) (by omega)
        rw [ite_eq_left hw2, hq, ite_eq_left (by rw [pow_succ] at hw2; omega), eqAtF_mod pt w,
          eqAtF_mod pt (w - 2 ^ pt.length), ← Nat.mod_eq_sub_mod (by omega)]
        simp [eqAtF]
      · rw [ite_eq_right hw2, ite_eq_right (by rw [pow_succ] at hw2; omega), zero_mul]

theorem dotF_eq : ∀ (a b : List F), a.length = b.length →
    dotF a b = ∑ j ∈ range a.length, a.getD j 0 * b.getD j 0 := by
  intro a b h
  unfold dotF
  rw [← sumF, sumF_eq_sum]
  induction a generalizing b with
  | nil => simp
  | cons x a ih =>
    rcases b with _ | ⟨y, b⟩
    · simp at h
    · simp only [List.zipWith_cons_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ']
      rw [ih b (by simpa using h)]
      simp [add_comm]

/-- **The verifier's `dot(eq[:n], w)`**: the equality-weighted sum of `w`. -/
theorem dot_eqKernelF (pt w : List F) (hn : w.length ≤ 2 ^ pt.length) :
    dotF ((eqKernelF pt).take w.length) w = ∑ j ∈ range w.length, eqAtF pt j * w.getD j 0 := by
  rw [dotF_eq _ _ (by simp [eqKernelF_length, hn]), List.length_take, eqKernelF_length,
    min_eq_left hn]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' := Finset.mem_range.1 hj
  rw [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hj', ← List.getD_eq_getElem?_getD,
    eqKernelF_getD, ite_eq_left (by omega)]

/-! ## The linear map's transpose -/

end

section

variable {F : Type} [Field F] [CharP F 2]

/-- The equality weights sum to one. -/
theorem sum_eqAtF : ∀ pt : List F, ∑ w ∈ range (2 ^ pt.length), eqAtF pt w = 1
  | [] => by simp
  | r :: rs => by
    rw [List.length_cons, sum_cube_succW, ← sum_eqAtF rs, Finset.sum_congr rfl fun w _ ↦ ?_]
    rw [eqAtF_succ, eqAtF_succ]
    have h1 : 2 * w % 2 = 0 := by omega
    have h2 : (2 * w + 1) % 2 = 1 := by omega
    have h3 : 2 * w / 2 = w := by omega
    have h4 : (2 * w + 1) / 2 = w := by omega
    simp only [h1, h2, h3, h4, ite_true, zero_ne_one, ite_false]
    rw [← add_mul, add_assoc, CharTwo.add_self_eq_zero, add_zero, one_mul]

end

end Lvm6
end -- part Lvm6EqKernel

section

/-!
# The group rule at `E2`

A ground group `e2SampleN g (n + 1)` (`Lvm6MbProg`) reads a nonce, draws `n + 1` challenges, and accepts only if the
first passes `powOK g` (lane 2 `< 2^(64 − g)`); its values are lanes 0–1 of each draw (`e2OfE`). The proof of work
looks at a lane the values do not, so an accepted bad tuple is a fraction `2^-g` of the bad `E2` tuples.

**Headline statements** (stable; the other Y1 modules consume them):

* `avgEN n f = |E|^-n · Σ_{c : Fin n → E} f c` — the average over `n` challenges;
* `avgEN_powOK_le (hg : g ≤ 64) (Q) (hQ : Nat.card {y // Q y} ≤ N · |E2|^m) :
    avgEN (m + 1) (fun c ↦ indE (powOK g (c 0) ∧ Q (fun i ↦ e2OfE (c i)))) ≤ errG g N` — the product rule;
* `szN_escape_grind (hg : g ≤ 64) (hP : P ≠ 0) (hd : P.totalDegree ≤ d) :
    avgEN (n + 1) (fun c ↦ indE (powOK g (c 0) ∧ MvPolynomial.eval (fun i ↦ e2OfE (c i)) P = 0)) ≤ errG g d`
  (`P : MvPolynomial (Fin (n + 1)) E2`; season 1's `sz_escape_grind` is `n = 0`);
* `e2SampleNSpecP` — the rule on any pre/postcondition: `Spec (e2SampleN g (n + 1)) Pre Post εmax 0 T` from reads
  keeping `Pre`, the escape `avgEN (n + 1) (powOK ∧ ¬ Post at the drawn history) ≤ e`, `e + T ≤ εmax`, `e < 1`;
* **`e2SampleNSpec`** — the `Doomed` form: from `Doomed C A` to `fun ys h ↦ ys.length = n + 1 ∧ Doomed C (A' ys) h`,
  lead `0`, given `hesc : ∀ q, ¬ A q → avgEN (n + 1) (fun c ↦ indE (powOK g (c 0) ∧ A' ((List.ofFn c).map e2OfE) q))
  ≤ e`, `L₀ · e + T ≤ εmax`, `εmax < 1`; `e2SampleNSpecPoly`: the escape event a nonzero polynomial of total degree
  `≤ d` vanishing (`e = errG g d`);
* **`e2SampleNSpecH`**, `e2SampleNSpecHCount` — the `HDoom` form (doom on a relation over the oracles `cands W`);
* `e2SampleSpecP`, **`e2SampleSpecH`** — one ground challenge (`e2Sample g`) on any pre/postcondition and in the
  `HDoom` form, the escape a count `≤ d` of bad `E2` values (`L₀ · errG g d`);
* `e2SampleN_one`, `e2SampleOneSpec` — `n = 1` is `e2Sample` with its value returned as a list.
-/

set_option autoImplicit false

namespace Lvm6.Mb

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open Lvm.E2V
open Finset
open scoped ENNReal

section Rule

variable {εmax T : ℝ≥0∞}

end Rule

section One

variable {εmax T : ℝ≥0∞}

end One

end Lvm6.Mb
end -- part Lvm6MbSample

end ScopeLvm6MbSample
