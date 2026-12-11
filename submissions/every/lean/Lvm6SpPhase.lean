-- New for lvm6 (WP SPH): the sponge phase `SP.spongePhase6` meets ASM's obligations: its doom transfer
-- `Stmt.spongeSpec6` (K1's `spongeSpec6` for the caller and core, season 1's `ksLinkSpecE2` for the
-- link), `PhasesFollow.sponge` against `Shape.spongePart`, and `Stmt.noCommit`.
import Lvm6SpProg
import Lvm6PlaceSp
import Lvm6AsmSpec
import Lvm6QKFollow
import Lvm6KMultiSponge
import Lvm6KBridge
import Lvm6KNoCommit
import Lvm6KS6
import LvmE2VKS
import Lvm6MultiaffPhases
import Lvm6MultiaffSponge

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

/-- The sponge block `SP` (slots 0–6, `2^21` words from `0`; active sub-slots `0..199` of `2^13`). -/
def spOf (q : Stack) (x : ℕ) : K := q x

/-- `Y`'s lane `l` at row `x` (slot 12, block `384 + l` of `2^13` words). -/
def yOf (q : Stack) (l x : ℕ) : K := q (x + 2 ^ 13 * (384 + l))

/-- The message lanes below the split: stream word `17x + l` (slot 7, `2^18` words). -/
def mOf (q : Stack) (x l : ℕ) : K := q (17 * x + l + 2 ^ 18 * 7)

/-- `X(i, l)`, the message lanes from the split (slot 12 from `28·2^13`, block `3296 + l` of `2^10`). -/
def xOf (q : Stack) (i l : ℕ) : K := q (i + 2 ^ 10 * (3296 + l))

/-- **The placements are the record's** (`place17`): `SP` at `spOff`, `Y`'s lane `ℓ` at `2^yLog·(yIdx + ℓ)`, the
stream at `recOff`, `X`'s lane `ℓ` at `2^xLog·(xIdx + ℓ)`; `SP`'s lane `ℓ` (claim 43) at `2^yLog·(spIdx + ℓ)`. -/
theorem placements_place17 (q : Stack) :
    (∀ x, spOf q x = q (x + place17.spOff)) ∧
      (∀ l x, spOf q (x + 2 ^ 13 * l) = q (x + 2 ^ place17.yLog * (place17.spIdx + l))) ∧
      (∀ l x, yOf q l x = q (x + 2 ^ place17.yLog * (place17.yIdx + l))) ∧
      (∀ x l, mOf q x l = q (17 * x + l + place17.recOff)) ∧
      (∀ i l, xOf q i l = q (i + 2 ^ place17.xLog * (place17.xIdx + l))) := by
  obtain ⟨hrec, hsp, -, -, -, -, -, hy, hspi, hx, -⟩ := place17_offsets
  have hyl : place17.yLog = 13 := rfl
  have hxl : place17.xLog = 10 := rfl
  refine ⟨fun x ↦ ?_, fun l x ↦ ?_, fun l x ↦ ?_, fun x l ↦ ?_, fun i l ↦ ?_⟩
  · rw [spOf, hsp, Nat.add_zero]
  · rw [spOf, hyl, hspi, Nat.zero_add]
  · rw [yOf, hyl, hy]
  · rw [mOf, hrec]; norm_num
  · rw [xOf, hxl, hx]

/-- The sponge link on the stack (season 1's `SpongeLink` over `contRows6`). -/
def LinkRel (q : Stack) : Prop :=
  Lvm.KG.SpongeLink 13 contRows6 (spOf q) (fun i l ↦ yOf q l i)
    (Lvm.KG.ksMsg (Lvm.KG.ksSplitN 13 10) (mOf q) (xOf q))

/-- **The sponge relation** of the stack (`ASM`'s `SGood`, multi-segment `D = 3, S = 8`). -/
def SGood6 (q : Stack) : Prop :=
  KB.RegionValidB 13 (spOf q) ∧ Lvm.KG.OutRel 13 25 (spOf q) (yOf q) ∧ LinkRel q

/-! ## The continuation rows -/

/-- The continuation rows of any placement lie in `[1, 2^13)` when the row ranges end below `2^13`. -/
theorem contRowsP_bounds (pl : Place) (hB : pl.B ≤ 2 ^ 13) (hK₁ : pl.K₁ + 32 ≤ 2 ^ 13)
    (hK₂ : pl.K₂ + 32 ≤ 2 ^ 13) : ∀ i ∈ contRowsP pl, 1 ≤ i ∧ i < 2 ^ 13 := by
  intro i hi
  simp only [contRowsP, List.mem_append, List.mem_map, List.mem_range] at hi
  rcases hi with (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩ <;> omega

/-- The continuation rows of any placement are distinct when the three row ranges are in order. -/
theorem contRowsP_nodup (pl : Place) (h₁ : pl.B ≤ pl.K₁ + 1) (h₂ : pl.K₁ + 31 ≤ pl.K₂) :
    (contRowsP pl).Nodup := by
  have h1 : ((List.range (pl.B - 1)).map (· + 1)).Nodup :=
    List.nodup_range.map fun a b h ↦ by simpa using h
  have h2 : ((List.range 31).map (pl.K₁ + 1 + ·)).Nodup :=
    List.nodup_range.map fun a b h ↦ by simpa using h
  have h3 : ((List.range 31).map (pl.K₂ + 1 + ·)).Nodup :=
    List.nodup_range.map fun a b h ↦ by simpa using h
  unfold contRowsP
  refine List.nodup_append.2 ⟨List.nodup_append.2 ⟨h1, h2, ?_⟩, h3, ?_⟩
  · intro a ha b hb
    simp only [List.mem_map, List.mem_range] at ha hb
    obtain ⟨x, hx, rfl⟩ := ha
    obtain ⟨y, hy, rfl⟩ := hb
    omega
  · intro a ha b hb
    simp only [List.mem_append, List.mem_map, List.mem_range] at ha hb
    obtain ⟨y, hy, rfl⟩ := hb
    rcases ha with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;> omega

theorem contRows6_bounds : ∀ i ∈ contRows6, 1 ≤ i ∧ i < 2 ^ 13 := by
  rw [contRows6_eq]
  exact contRowsP_bounds place17 (by decide) (by decide) (by decide)

theorem contRows6_nodup : contRows6.Nodup := by
  rw [contRows6_eq]
  exact contRowsP_nodup place17 (by decide) (by decide)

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

theorem ksSplit_eq : Lvm.KG.ksSplitN 13 10 = 7168 := by
  unfold Lvm.KG.ksSplitN; norm_num

/-- **S's sponge claims give the multi-segment sponge claims and the link's** at `P17`'s 24 stack variables. -/
theorem claims_of_holds {o : K.SpOut} (hs : KB.SpongeShapeB 13 o) {lk : LinkOut}
    (hρ : lk.2.1.1.length = 13) {q : Stack} (hH : (spS o lk).Holds 24 q) :
    KsClaimsE2 13 10 (spOf q) (fun x l ↦ yOf q l x) (mOf q) (xOf q) (lk.1.drop 13) lk.2.1.1
        lk.2.2 ∧ KB.SpongeClaimsB 13 25 (spOf q) (yOf q) o := by
  obtain ⟨hr, -, -, -, hϱ, -, hpt, hsl⟩ := hs
  have hC : ∀ c ∈ (spS o lk).claims, c.Holds 24 q := hH.2
  have hmem : ∀ c ∈ [cY lk, cIn lk, cM lk, cX lk], c ∈ (spS o lk).claims := fun c hc ↦
    List.mem_cons_of_mem _ (List.mem_append_right _ hc)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, fun i hi ↦ ?_⟩, fun l hl ↦ ?_⟩
  · have h := sum_holds (range 25) (fun l ↦ eqAtF (lk.1.drop 13) l)
      (fun l ↦ lk.2.1.1 ++ bitsF (384 + l) 11) (fun l _ ↦ by simp [hρ])
      (hC (cY lk) (hmem _ (by simp)))
    rw [← h]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl' := Finset.mem_range.1 hl
    rw [blockN (m := 24) hρ rfl (by norm_num; omega), stepMleF_eq]
    rfl
  · have h := sum_holds (range 25) (fun l ↦ eqAtF (lk.1.drop 13) l)
      (fun l ↦ lk.2.1.1 ++ bitsF (0 + l) 11) (fun l _ ↦ by simp [hρ])
      (hC (cIn lk) (hmem _ (by simp)))
    rw [← h]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl' := Finset.mem_range.1 hl
    rw [blockN (m := 24) hρ rfl (by norm_num; omega), stepMleF_eq]
    congr 2
    funext x
    unfold spOf
    congr 1
    ring
  · have h := sum_holds (range 17 ×ˢ range 7168)
      (fun i ↦ eqAtF (lk.1.drop 13) i.1 * eqAtF lk.2.1.1 i.2)
      (fun i ↦ bitsF (17 * i.2 + i.1 + 2 ^ 18 * 7) 24) (fun i _ ↦ by simp)
      (hC (cM lk) (hmem _ (by simp)))
    rw [← h, Finset.sum_product, ksSplit_eq]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl' := Finset.mem_range.1 hl
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx' := Finset.mem_range.1 hx
    rw [stepMleK_bits (by norm_num; omega)]
    unfold mOf
    ring
  · have h := sum_holds (range 17) (fun l ↦ eqAtF (lk.1.drop 13) l)
      (fun l ↦ lk.2.1.1.take 10 ++ bitsF (3296 + l) 14) (fun l _ ↦ by simp [hρ])
      (hC (cX lk) (hmem _ (by simp)))
    rw [← h]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl' := Finset.mem_range.1 hl
    rw [blockN (m := 24) (by simp [hρ]) rfl (by norm_num; omega), stepMleF_eq]
    rfl
  · simp [hr, hϱ]
  · have h := pt_holds (p := o.1 ++ o.2.2.1.ϱm ++ bitsF 0 3) (by simp [hr, hϱ])
      (hC _ List.mem_cons_self)
    rw [blockN (m := 24) (h := 21) (by simp [hr, hϱ]) rfl (by norm_num)] at h
    simp only [Nat.mul_zero, Nat.add_zero] at h
    exact h
  · exact hpt
  · exact hsl
  · have h1 := hH.1 ⟨i, hi⟩
    simp only [spS] at h1
    rw [← h1, Fin.sum_univ_eq_sum_range
      (fun x ↦ eqPt (o.2.2.2.pt ++ bitsF 0 3) (boolPt 24 x) * bitE (q x) i)]
    have hlen : (o.2.2.2.pt ++ bitsF 0 3 : List E2).length = 24 := by simp [hpt]
    rw [Finset.sum_congr rfl fun x _ ↦ by rw [eqPtN hlen]]
    refine (sum_block hpt (by norm_num : 0 < 2 ^ 3) (fun n ↦ bitE (q n) i)).trans ?_
    exact Finset.sum_congr rfl fun x _ ↦ by rw [Nat.mul_zero, Nat.add_zero, K.bitE_eq]; rfl
  · have h := pt_holds (p := o.1 ++ bitsF (384 + l) 11) (by simp [hr])
      (hC _ (List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_map.2 ⟨l, List.mem_range.2 hl, rfl⟩))))
    rw [blockN (m := 24) hr rfl (by norm_num; omega)] at h
    exact h

/-! ## The doom transfer -/

variable {β : Type} [Finite β] {C : List Ev → Set β}

open Classical in
/-- **The sponge body in season 1's doom shape**: multi-segment caller and core with the link relation
carried, the link with the caller's claims carried, then the placement. -/
noncomputable def bodySpec (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1) (stk : β → Stack)
    (R : β → Prop) :
    Spec spongeBody (Doomed C (fun q ↦ SGood6 (stk q) ∧ R q))
      (fun out hist ↦ Doomed C (fun q ↦ out.Holds 24 (stk q) ∧ R q) hist) εS 0 0 :=
  ((KB.spongeSpecMulti 13 25 (by norm_num) le_rfl C hst hcard (fun q ↦ spOf (stk q))
      (fun q ↦ yOf (stk q)) (fun q ↦ LinkRel (stk q) ∧ R q) 0 zero_le).some.mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨h1, h2, h3, hR⟩ ↦ ⟨⟨h1, h2, h3⟩, hR⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun o ↦
  if hs : KB.SpongeShapeB 13 o then
    ((ksLinkSpecE2 hst hcard 13 10 (by norm_num) contRows6 contRows6_nodup contRows6_bounds
        (fun q ↦ spOf (stk q)) (fun q x l ↦ yOf (stk q) l x) (fun q ↦ mOf (stk q))
        (fun q ↦ xOf (stk q)) (fun q ↦ KB.SpongeClaimsB 13 25 (spOf (stk q)) (yOf (stk q)) o ∧ R q)
        (T := 0) zero_le).some.mono
      (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hl, hc, hR⟩ ↦ ⟨hc, hl, hR⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun lk ↦
    (Spec.ret (Post := fun out hist ↦ Doomed C (fun q ↦ out.Holds 24 (stk q) ∧ R q) hist)
        (spS o lk)).mono
      (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hH, hR⟩ ↦
        ⟨(claims_of_holds hs hd.1 hH).1, (claims_of_holds hs hd.1 hH).2, hR⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hs hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-- **ASM's sponge obligation**: `Stmt.spongeSpec6 spongePhase6` with the relation `SGood6`. -/
theorem spongeSpecS6 : Stmt.spongeSpec6 spongePhase6 (fun _ q ↦ SGood6 q) := by
  intro sh x
  unfold spongePhase6
  split_ifs with hs
  · rw [hs.1]
    exact K.doomSpec_of fun {β} _ C hst hcard stk R ↦ ⟨bodySpec hst hcard stk R⟩
  · intro C R G _ _
    exact ⟨Spec.fail⟩

/-! ## The schedule and no commitment -/

theorem spongePart_P17 : P17.spongePart = KB.spItemsB 13 ++ QK.linkItems 13 := by
  decide +kernel

theorem spongeBody_follows (L : List V.Lev) :
    Follows spongeBody (opsOf L (KB.spItemsB 13 ++ QK.linkItems 13)) := by
  rw [opsOf_append, ← List.append_nil (opsOf L (QK.linkItems 13))]
  exact Follows.bind' (KB.spCaller6Multi_follows L 13 (by norm_num)) fun _ ↦
    Follows.bind' (QK.ksLink_follows L 13 10 contRows6) fun _ ↦ rfl

/-- **ASM's `PhasesFollow.sponge`**: the sponge phase follows `Shape.spongePart` at every shape. -/
theorem spongePhase6_follows (sh : Shape) (x : Hdr) :
    Follows (spongePhase6 sh x) (opsOf sh.levs sh.spongePart) := by
  unfold spongePhase6
  split_ifs with hs
  · rw [hs.2, spongePart_P17]
    exact spongeBody_follows sh.levs
  · trivial

/-- **The sponge phase commits nothing.** -/
theorem spongePhase6_noCommit (sh : Shape) (x : Hdr) : Stmt.noCommit (spongePhase6 sh x) := by
  unfold spongePhase6
  split_ifs
  · refine QK.nc_of_follows (spongeBody_follows []) (QK.ops_nocap [] _ ?_)
    refine QK.allS_append ?_ ?_
    · rw [KB.spItemsB_eq]
      exact QK.allS_append (QK.allS_rep (by simp [QK.AllS, QK.simpleB]) _)
        (QK.allS_append (by simp [QK.AllS, QK.simpleB])
          (QK.allS_append (KB.allS_headB 13) (QK.allS_append (QK.allS_rep (QK.allS_rnd 2 2) _)
            (by simp [QK.AllS, QK.simpleB]))))
    · rw [QK.linkItems_eq]
      exact QK.allS_append (QK.allS_rep (by simp [QK.AllS, QK.simpleB]) _)
        (QK.allS_append (QK.allS_rep (QK.allS_rnd 2 2) _) (by simp [QK.AllS, QK.simpleB]))
  · intro _ _ hl
    exact VerifierProgram.NoCommit.reach_commits (show VerifierProgram.NoCommit VerifierProgram.fail from trivial) hl

/-- `PhasesFollow.sponge` for ASM's `phases6`. -/
theorem phases6_sponge_follows
    (typed : Shape → Hdr → VerifierProgram (List StackClaim6))
    (ring : Shape → List SliceClaim → List StackClaim6 → VerifierProgram StackClaim6)
    (whir : Shape → StackClaim6 → VerifierProgram Bool) (sh : Shape) (x : Hdr) :
    Follows ((phases6 typed ring whir).sponge sh x) (opsOf sh.levs sh.spongePart) :=
  spongePhase6_follows sh x

/-- `PhaseSpecs.sponge` and `PhaseSpecs.ncSponge` for ASM's `phases6`. -/
theorem phases6_sponge_spec
    (typed : Shape → Hdr → VerifierProgram (List StackClaim6))
    (ring : Shape → List SliceClaim → List StackClaim6 → VerifierProgram StackClaim6)
    (whir : Shape → StackClaim6 → VerifierProgram Bool) :
    Stmt.spongeSpec6 (phases6 typed ring whir).sponge (fun _ q ↦ SGood6 q) ∧
      ∀ sh x, Stmt.noCommit ((phases6 typed ring whir).sponge sh x) :=
  ⟨spongeSpecS6, spongePhase6_noCommit⟩

/-- **`PhasesFollow` for `phases6`** from the typed, ring and opening phases' facts. -/
theorem phases6_follows {typed : Shape → Hdr → VerifierProgram (List StackClaim6)}
    {ring : Shape → List SliceClaim → List StackClaim6 → VerifierProgram StackClaim6}
    {whir : Shape → StackClaim6 → VerifierProgram Bool} {sh : Shape}
    (hty : ∀ x, Follows (typed sh x) (opsOf sh.levs (sh.subT.typed ++ sh.subT.bus)))
    (hr : ∀ sl st, Follows (ring sh sl st) (opsOf sh.levs sh.ringPart))
    (hw : ∀ cl, Follows (whir sh cl) (opsOf sh.levs sh.openPart)) :
    PhasesFollow (phases6 typed ring whir) sh :=
  ⟨commit6_follows sh, treeProgS6_follows sh, spongePhase6_follows sh, hty, hr, hw⟩

/-- **`PhaseSpecs` for `phases6`** (sponge relation `SGood6`) from the commitment's, typed, ring
and opening phases' statements; the multiaffinity of the commitment's, tree's and sponge's claims is
WP MA's (`commit6_ma`, `treeProgS6_ma`, `spongePhase6_ma`), the typed phases' a hypothesis (WP MA's
`typedPhase6_ma_at` for `Ty.typedPhase6`). -/
theorem phases6_specs {typed : Shape → Hdr → VerifierProgram (List StackClaim6)}
    {ring : Shape → List SliceClaim → List StackClaim6 → VerifierProgram StackClaim6}
    {whir : Shape → StackClaim6 → VerifierProgram Bool} {I : Shape → OpeningIface}
    {TGood : Hdr → Stack → Prop}
    (hc : Stmt.commitSpec6 I commit6) (hty : Stmt.typedSpecE typed TGood)
    (hr : Stmt.ringSpec6 ring) (ho : Stmt.openSpec6 I whir) (hL : ∀ sh, (I sh).L₀ ≤ sh.L₀)
    (ncT : ∀ sh x, Stmt.noCommit (typed sh x)) (ncR : ∀ sh sl st, Stmt.noCommit (ring sh sl st))
    (maT : Stmt.typedMA typed) :
    PhaseSpecs (phases6 typed ring whir) I (fun _ q ↦ SGood6 q) TGood :=
  ⟨hc, treeSpecS6, spongeSpecS6, hty, hr, ho, hL, treeProgS6_noCommit, spongePhase6_noCommit,
    ncT, ncR, commit6_ma, treeProgS6_ma, spongePhase6_ma, maT⟩

end Lvm6.SP
