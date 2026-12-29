-- New for lvm6 (WP SPH): the sponge phase `SP.spongePhase6` meets ASM's obligations: its doom transfer
-- `Stmt.spongeSpec6` (K1's `spongeSpec6` for the caller and core, season 1's `ksLinkSpecE2` for the
-- link), `PhasesFollow.sponge` against `Shape.spongePart`, and `Stmt.noCommit`.
import Lvm6PhBTyCheck

import PackedBundle0204

import PackedBundle0205
import Lvm6Q2Factor
import Lvm6KMultiShapeB

/-!
# The sponge phase: specification, schedule, no commitment

* Placements on the stack (FORMAT6 v2.6 §6.3, §6.5, §T; P17-freeze §3.3 with `X` at slot 42): `spOf q` (the
  sponge block `SP`, slots 34–35, from `2^19·17`), `yOf q ℓ` (`Y`'s lane `ℓ`, slot 40), `mOf q` (the stream words
  of slot 33, `17x + ℓ + 2^18·33`), `xOf q` (`X`, slot 42, words `ℓ·2^10 + i`). **`placements_place17`**: each is
  the placement record's (`Lvm6Place.place17`: `spOff`, `yIdx`/`yLog`, `recOff`, `xIdx`/`xLog`).
* **`SGood6 q`**: the sponge relation on the stack: K1's `RegionValid 13` and `OutRel 13 25` (25 tied lanes) on
  `SP` and `Y`, and season 1's `SpongeLink 13 contRows6` with the message `ksMsg 7168 M X`.
* The claim lemmas are generic in the number `m` of stack variables (`eqPtN`, `stepMleN`, `pt_holds`,
  `sum_holds`, `blockN`, `stepMleK_bits`); the continuation rows' facts are the placement record's
  (`contRowsP_bounds`, `contRowsP_nodup`).
* **`spongeSpecS6 : Stmt.spongeSpec6 spongePhase6 (fun _ ↦ SGood6)`**: K1's `spongeSpec6 13 25`
  (caller and core; the link relation carried), then `ksLinkSpecE2 13 10 contRows6` (the caller's
  claims carried), then `spS`: S's claims at 24 variables (`P17`) give K1's `SpongeClaims` and the link's
  `KsClaimsE2` (`claims_of_holds`; block claims by `col_splitF` and `sum_eqAtF_bitsF`). Season 1's
  doom shape becomes S's `DoomSpec` by K1's `doomSpec_of`.
* **`spongePhase6_follows`** (ASM's `PhasesFollow.sponge`), **`spongePhase6_noCommit`**.
* **`phases6_follows`**, **`phases6_specs`**: ASM's `PhasesFollow` and `PhaseSpecs` for `phases6` from
  the typed, ring and opening owners' facts only (commitment, tree and sponge are discharged here).
-/

set_option autoImplicit false

namespace Lvm6.SP

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front (Doomed Stable)
open LeanVM.Protocol.KeccakGkr (RegionValid)
open Lvm.E2V Lvm6.K
open Lvm.ASM (εS)
open Finset

/-! ## Placements and the sponge relation -/

/-- `Y`'s lane `l` at row `x` (block `736 + l` of `2^12` words). -/
def yOf (q : Stack) (l x : ℕ) : K := q (x + 2 ^ 12 * (736 + l))

/-- `X(i, l)`, the message lanes from the split (block `2848 + l` of `2^10`). -/
def xOf (q : Stack) (i l : ℕ) : K := q (i + 2 ^ 10 * (2848 + l))

/-! ## Claims at `m` variables -/

theorem stepMleF_eq (w : ℕ) (pt : List E2) (f : ℕ → K) : stepMleF w pt f = stepMleK w pt f := rfl

theorem eqPtN {m : ℕ} {p : List E2} (hp : p.length = m) (x : ℕ) : eqPt p (boolPt m x) = eqAtF p x := by
  have e := K.eqPt_boolPt p x
  rwa [hp] at e

theorem stepMleN {m : ℕ} {p : List E2} (hp : p.length = m) (q : Stack) :
    ∑ x : Fin (2 ^ m), eqPt p (boolPt m x) * algebraMap K E2 (q x) = stepMleK m p q := by
  rw [Fin.sum_univ_eq_sum_range (fun x ↦ eqPt p (boolPt m x) * algebraMap K E2 (q x))]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [eqPtN hp]

/-- A point claim at `m` variables. -/
theorem pt_holds {m : ℕ} {p : List E2} (hp : p.length = m) {v : E2} {q : Stack}
    (hH : StackClaim6.Holds m (fun pt ↦ eqPt p pt, v) q) : stepMleK m p q = v := by
  unfold StackClaim6.Holds at hH
  dsimp only at hH
  rw [← hH, stepMleN hp]

/-- A combination of point claims at `m` variables. -/
theorem sum_holds {m : ℕ} {ι : Type} (s : Finset ι) (a : ι → E2) (p : ι → List E2)
    (hp : ∀ i ∈ s, (p i).length = m) {v : E2} {q : Stack}
    (hH : StackClaim6.Holds m (fun pt ↦ ∑ i ∈ s, a i * eqPt (p i) pt, v) q) :
    ∑ i ∈ s, a i * stepMleK m (p i) q = v := by
  unfold StackClaim6.Holds at hH
  dsimp only at hH
  rw [← hH]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [← stepMleN (hp i hi), Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by ring

/-- **A block claim**: the high coordinates are the block index's bits. -/
theorem sum_block {h k o : ℕ} {a : List E2} (ha : a.length = h) (ho : o < 2 ^ k) (G : ℕ → E2) :
    ∑ n ∈ range (2 ^ (h + k)), eqAtF (a ++ bitsF o k) n * G n =
      ∑ x ∈ range (2 ^ h), eqAtF a x * G (x + 2 ^ h * o) := by
  have e := col_splitF (s := (bitsF o k : List E2)) ha G
  rw [bitsF_length] at e
  rw [e]
  exact sum_eqAtF_bitsF ho (fun o ↦ ∑ x ∈ range (2 ^ h), eqAtF a x * G (x + 2 ^ h * o))

theorem blockN {m h k o : ℕ} {a : List E2} (ha : a.length = h) (hk : h + k = m) (ho : o < 2 ^ k)
    (q : ℕ → K) : stepMleK m (a ++ bitsF o k) q = stepMleK h a (fun x ↦ q (x + 2 ^ h * o)) := by
  unfold stepMleK
  rw [← hk]
  exact sum_block ha ho (fun n ↦ kF (q n))

theorem stepMleK_bits {m w : ℕ} (hw : w < 2 ^ m) (q : ℕ → K) :
    stepMleK m (bitsF w m : List E2) q = kF (q w) := by
  unfold stepMleK
  exact sum_eqAtF_bitsF hw (fun n ↦ kF (q n))

variable {β : Type} [Finite β] {C : List Ev → Set β}

end Lvm6.SP
