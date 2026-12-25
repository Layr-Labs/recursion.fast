-- M-s2 (S4 package WP2): the S4 sponge phase `spongePhase6` meets ASM's obligations: its doom transfer
-- `Stmt.spongeSpec6 spongePhase6 SGood6` (the multi-segment caller and core at `D = 6, S = 4`, season 1's link),
-- the schedule (`Follows … sh.spongePart` at every shape) and `Stmt.noCommit`, at `place17s4`. Next to
-- `Lvm6SpPhase` (`D = 3, S = 8`, `place17`); `spOf` and the claim-at-`m`-variables lemmas are shared. The
-- `phases6` assembly (with the sponge claims' multiaffinity) is the verifier package's.
import Lvm6SpPhaseD3
import Lvm6SpProg
import Lvm6KMultiSponge

set_option autoImplicit false

namespace Lvm6.SP

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front (Doomed Stable)
open LeanVM.Protocol.KeccakGkr (RegionValid)
open Lvm.E2V Lvm6.K
open Lvm.ASM (εS)
open Finset

/-! ## Placements and the sponge relation (`place17s4`) -/

/-- `Y`'s lane `l` at row `x` (block `640 + l` of `2^12` words). -/
def yOf (q : Stack) (l x : ℕ) : K := q (x + 2 ^ 12 * (640 + l))

/-- The message lanes below the split: stream word `17x + l` (at `39·2^16`). -/
def mOf (q : Stack) (x l : ℕ) : K := q (17 * x + l + 2 ^ 16 * 39)

/-- `X(i, l)`, the message lanes from the split (block `2464 + l` of `2^10`). -/
def xOf (q : Stack) (i l : ℕ) : K := q (i + 2 ^ 10 * (2464 + l))

/-- **The placements are the record's** (`place17s4`): `SP` at `spOff`, `Y`'s lane `ℓ` at `2^yLog·(yIdx + ℓ)`, the
stream at `recOff`, `X`'s lane `ℓ` at `2^xLog·(xIdx + ℓ)`; `SP`'s lane `ℓ` (claim 43) at `2^yLog·(spIdx + ℓ)`. -/
theorem placements_place17 (q : Stack) :
    (∀ x, spOf q x = q (x + place17s4.spOff)) ∧
      (∀ l x, spOf q (x + 2 ^ 12 * l) = q (x + 2 ^ place17s4.yLog * (place17s4.spIdx + l))) ∧
      (∀ l x, yOf q l x = q (x + 2 ^ place17s4.yLog * (place17s4.yIdx + l))) ∧
      (∀ x l, mOf q x l = q (17 * x + l + place17s4.recOff)) ∧
      (∀ i l, xOf q i l = q (i + 2 ^ place17s4.xLog * (place17s4.xIdx + l))) := by
  obtain ⟨hrec, hsp, -, -, -, -, hy, hspi, hx, -, -⟩ := place17s4_offsets
  have hyl : place17s4.yLog = 12 := rfl
  have hxl : place17s4.xLog = 10 := rfl
  refine ⟨fun x ↦ ?_, fun l x ↦ ?_, fun l x ↦ ?_, fun x l ↦ ?_, fun i l ↦ ?_⟩
  · rw [spOf, hsp]; norm_num
  · rw [spOf, hyl, hspi]; exact congrArg q (by ring)
  · rw [yOf, hyl, hy]
  · rw [mOf, hrec]; norm_num
  · rw [xOf, hxl, hx]

/-- The sponge link on the stack (season 1's `SpongeLink` over `contRows6`, S4). -/
def LinkRel (q : Stack) : Prop :=
  Lvm.KG.SpongeLink 12 contRows6 (spOf q) (fun i l ↦ yOf q l i)
    (Lvm.KG.ksMsg (Lvm.KG.ksSplitN 12 10) (mOf q) (xOf q))

/-- **The sponge relation** of the stack (`ASM`'s `SGood`, multi-segment `D = 6, S = 4`). -/
def SGood6 (q : Stack) : Prop :=
  KB.RegionValidB 12 (spOf q) ∧ Lvm.KG.OutRel 12 25 (spOf q) (yOf q) ∧ LinkRel q

theorem contRows6_bounds : ∀ i ∈ contRows6, 1 ≤ i ∧ i < 2 ^ 12 := by
  rw [contRows6_eq]
  exact contRowsP_bounds place17s4 (by decide) (by decide) (by decide)

theorem contRows6_nodup : contRows6.Nodup := by
  rw [contRows6_eq]
  exact contRowsP_nodup place17s4 (by decide) (by decide)

/-- **S's sponge claims give the multi-segment sponge claims and the link's** at `P17`'s 22 stack variables. -/
theorem claims_of_holds {o : K.SpOut} (hs : KB.SpongeShapeB 12 o) {lk : LinkOut}
    (hρ : lk.2.1.1.length = 12) {q : Stack} (hH : (spS o lk).Holds 22 q) :
    KsClaimsE2 12 10 (spOf q) (fun x l ↦ yOf q l x) (mOf q) (xOf q) (lk.1.drop 12) lk.2.1.1
        lk.2.2 ∧ KB.SpongeClaimsB 12 25 (spOf q) (yOf q) o := by
  obtain ⟨hr, -, -, -, hϱ, -, hpt, hsl⟩ := hs
  have hC : ∀ c ∈ (spS o lk).claims, c.Holds 22 q := hH.2
  have hmem : ∀ c ∈ [cY lk, cIn lk, cM lk, cX lk], c ∈ (spS o lk).claims := fun c hc ↦
    List.mem_cons_of_mem _ (List.mem_append_right _ hc)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, fun i hi ↦ ?_⟩, fun l hl ↦ ?_⟩
  · have h := sum_holds (range 25) (fun l ↦ eqAtF (lk.1.drop 12) l)
      (fun l ↦ lk.2.1.1 ++ bitsF (640 + l) 10) (fun l _ ↦ by simp [hρ])
      (hC (cY lk) (hmem _ (by simp)))
    rw [← h]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl' := Finset.mem_range.1 hl
    rw [blockN (m := 22) hρ rfl (by norm_num; omega), stepMleF_eq]
    rfl
  · have h := sum_holds (range 25) (fun l ↦ eqAtF (lk.1.drop 12) l)
      (fun l ↦ lk.2.1.1 ++ bitsF (512 + l) 10) (fun l _ ↦ by simp [hρ])
      (hC (cIn lk) (hmem _ (by simp)))
    rw [← h]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl' := Finset.mem_range.1 hl
    rw [blockN (m := 22) hρ rfl (by norm_num; omega), stepMleF_eq]
    congr 2
    funext x
    unfold spOf
    congr 1
    ring
  · have h := sum_holds (range 17 ×ˢ range 3072)
      (fun i ↦ eqAtF (lk.1.drop 12) i.1 * eqAtF lk.2.1.1 i.2)
      (fun i ↦ bitsF (17 * i.2 + i.1 + 2 ^ 16 * 39) 22) (fun i _ ↦ by simp)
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
  · have h := sum_holds (range 17) (fun l ↦ eqAtF (lk.1.drop 12) l)
      (fun l ↦ lk.2.1.1.take 10 ++ bitsF (2464 + l) 12) (fun l _ ↦ by simp [hρ])
      (hC (cX lk) (hmem _ (by simp)))
    rw [← h]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl' := Finset.mem_range.1 hl
    rw [blockN (m := 22) (by simp [hρ]) rfl (by norm_num; omega), stepMleF_eq]
    rfl
  · simp [hr, hϱ]
  · have h := pt_holds (p := o.1 ++ o.2.2.1.ϱm ++ bitsF 2 2) (by simp [hr, hϱ])
      (hC _ List.mem_cons_self)
    rw [blockN (m := 22) (h := 20) (by simp [hr, hϱ]) rfl (by norm_num)] at h
    rw [show 2 ^ 20 * 2 = 2 ^ 21 by norm_num] at h
    exact h
  · exact hpt
  · exact hsl
  · have h1 := hH.1 ⟨i, hi⟩
    simp only [spS] at h1
    rw [← h1, Fin.sum_univ_eq_sum_range
      (fun x ↦ eqPt (o.2.2.2.pt ++ bitsF 2 2) (boolPt 22 x) * bitE (q x) i)]
    have hlen : (o.2.2.2.pt ++ bitsF 2 2 : List E2).length = 22 := by simp [hpt]
    rw [Finset.sum_congr rfl fun x _ ↦ by rw [eqPtN hlen]]
    refine (sum_block hpt (by norm_num : 2 < 2 ^ 2) (fun n ↦ bitE (q n) i)).trans ?_
    exact Finset.sum_congr rfl fun x _ ↦ by rw [show 2 ^ 20 * 2 = 2 ^ 21 by norm_num, K.bitE_eq]; rfl
  · have h := pt_holds (p := o.1 ++ bitsF (640 + l) 10) (by simp [hr])
      (hC _ (List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_map.2 ⟨l, List.mem_range.2 hl, rfl⟩))))
    rw [blockN (m := 22) hr rfl (by norm_num; omega)] at h
    exact h

/-! ## The doom transfer -/

variable {β : Type} [Finite β] {C : List Ev → Set β}

open Classical in
/-- **The sponge body in season 1's doom shape**: multi-segment caller and core with the link relation
carried, the link with the caller's claims carried, then the placement. -/
noncomputable def bodySpec (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1) (stk : β → Stack)
    (R : β → Prop) :
    Spec spongeBody (Doomed C (fun q ↦ SGood6 (stk q) ∧ R q))
      (fun out hist ↦ Doomed C (fun q ↦ out.Holds 22 (stk q) ∧ R q) hist) εS 0 0 :=
  ((KB.spongeSpecMulti 12 25 (by norm_num) le_rfl C hst hcard (fun q ↦ spOf (stk q))
      (fun q ↦ yOf (stk q)) (fun q ↦ LinkRel (stk q) ∧ R q) 0 zero_le).some.mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨h1, h2, h3, hR⟩ ↦ ⟨⟨h1, h2, h3⟩, hR⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun o ↦
  if hs : KB.SpongeShapeB 12 o then
    ((ksLinkSpecE2 hst hcard 12 10 (by norm_num) contRows6 contRows6_nodup contRows6_bounds
        (fun q ↦ spOf (stk q)) (fun q x l ↦ yOf (stk q) l x) (fun q ↦ mOf (stk q))
        (fun q ↦ xOf (stk q)) (fun q ↦ KB.SpongeClaimsB 12 25 (spOf (stk q)) (yOf (stk q)) o ∧ R q)
        (T := 0) zero_le).some.mono
      (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hl, hc, hR⟩ ↦ ⟨hc, hl, hR⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun lk ↦
    (Spec.ret (Post := fun out hist ↦ Doomed C (fun q ↦ out.Holds 22 (stk q) ∧ R q) hist)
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

theorem spongeBody_follows (L : List V.Lev) :
    Follows spongeBody (opsOf L (KB.spItemsB 12 ++ QK.linkItems 12)) := by
  rw [opsOf_append, ← List.append_nil (opsOf L (QK.linkItems 12))]
  exact Follows.bind' (KB.spCaller6Multi_follows L 12 (by norm_num)) fun _ ↦
    Follows.bind' (QK.ksLink_follows L 12 10 contRows6) fun _ ↦ rfl

/-- **ASM's `PhasesFollow.sponge`**: the sponge phase follows `Shape.spongePart` at every shape. -/
theorem spongePhase6_follows (sh : Shape) (x : Hdr) :
    Follows (spongePhase6 sh x) (opsOf sh.levs sh.spongePart) := by
  unfold spongePhase6
  split_ifs with hs
  · rw [hs.2]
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
          (QK.allS_append (KB.allS_headB 12) (QK.allS_append (QK.allS_rep (QK.allS_rnd 2 2) _)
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
