-- New for H6 (shape B): the sponge phase of the pure-node proof (SPEC-B v1 §2 rows 3–5, §3.2, §4 claims 1–31): K1's
-- caller and core at `h = 14` (`spCaller6 14`, the generic `spongeSpec6 14 25`), the two-half link
-- `ksLinkProgE2H 13 10 (rowsH 13 contRows6)`, the output placed on shape B's stack of `2^23` words.
import Lvm6SpPhase
import Lvm6KsHHalf
import Lvm6Q2Place
import Lvm6KMultiSponge

/-!
# The shape-B sponge phase (`D = 3, S = 8` multi-segment GKR, tight spare-slot packing)

Placements (`Lvm6Q2Place.placeB`): `SP` (slots 0–15, `2^22` words from `0`, active sub-slots `0..199`) word
`x + 2^14·ℓ` at `x + 2^14·ℓ`; `Y` lane `ℓ` of row `x` at `x + 2^14·(200 + ℓ)`; child `t`'s stream word `17x + ℓ`
at `17x + ℓ + 2^18·streamSlotB t` (`15` for `t = 0`, `24` for `t = 1`); `X(i, ℓ)` at `i + 2^11·(1824 + ℓ)`
(`i = i′ + 1024·t`).

* `SGoodB q`: `KB.RegionValidB 14` and `OutRel 14 25` on `SP`/`Y`, `SpongeLink 14 contRowsB` with `msgH 13 10`.
* `spSB o lk`: the slices at `(pt, bits 0 on 1)` and claims 1–31 at 23 variables.
* **`claims_of_holdsB`**, **`bodySpecB`**: from doom of `SGoodB ∧ R` to doom of "the claims hold ∧ R" (lead 0,
  `εS`); the core at `h = 14` is `KB.spongeSpecMulti 14 25`.
* `spongeBodyB_follows` against `spongePartB P17B`, `spongeBodyB_noCommit`.
-/

set_option autoImplicit false

namespace Lvm6.SPB

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front (Doomed Stable)
open Lvm.E2V Lvm6.K Lvm6.SP Lvm6.KsH
open Lvm.ASM (εS)
open Finset

/-! ## Placements and the relation -/

/-- Stream slot of child `t` (`15` for copy A inside SP spare sub-slots `240..255`, `24` for copy B). -/
def streamSlotB (t : ℕ) : ℕ := if t = 0 then 15 else 24

/-- `SP` (slots 0–15, `2^22` words from `0`; word `x + 2^14·ℓ`). -/
def spOfB (q : Stack) (x : ℕ) : K := q x

/-- `Y`'s lane `l` at row `x` (sub-slot `200 + l` of `2^14` words). -/
def yOfB (q : Stack) (l x : ℕ) : K := q (x + 2 ^ 14 * (200 + l))

/-- Child `t`'s stream word `17x + l` (slot `streamSlotB t`). -/
def mOfB (q : Stack) (t x l : ℕ) : K := q (17 * x + l + 2 ^ 18 * streamSlotB t)

/-- `X(i, l)` (sub-blocks `1824 + l` of `2^11` words, from `228·2^14 = 57·2^16`). -/
def xOfB (q : Stack) (i l : ℕ) : K := q (i + 2 ^ 11 * (1824 + l))

/-- The continuation rows of both halves. -/
def contRowsB : List ℕ := rowsH 13 contRows6

theorem contRowsB_bounds : ∀ i ∈ contRowsB, 1 ≤ i ∧ i < 2 ^ 14 := by
  intro i hi
  simp only [contRowsB, rowsH, List.mem_append, List.mem_map] at hi
  rcases hi with h | ⟨r, hr, rfl⟩
  · have := contRows6_bounds i h; omega
  · have := contRows6_bounds r hr; omega

theorem contRowsB_nodup : contRowsB.Nodup := by
  unfold contRowsB rowsH
  refine List.nodup_append.2 ⟨contRows6_nodup, contRows6_nodup.map fun a b h ↦ by simpa using h, ?_⟩
  intro a ha b hb
  simp only [List.mem_map] at hb
  obtain ⟨r, hr, rfl⟩ := hb
  have h1 := contRows6_bounds a ha
  have h2 := contRows6_bounds r hr
  omega

/-- The two-half sponge link on the stack. -/
def LinkRelB (q : Stack) : Prop :=
  Lvm.KG.SpongeLink 14 contRowsB (spOfB q) (fun i l ↦ yOfB q l i) (msgH 13 10 (mOfB q) (xOfB q))

/-- **The sponge relation of a shape-B stack.** -/
def SGoodB (q : Stack) : Prop :=
  KB.RegionValidB 14 (spOfB q) ∧ Lvm.KG.OutRel 14 25 (spOfB q) (yOfB q) ∧ LinkRelB q

/-! ## The program and its output -/

/-- Claim 2: `sp̃(r, ϱm) = c_out` (SP, selector 0 on 1 bit). -/
def cOutB (o : K.SpOut) : StackClaim6 :=
  (fun pt ↦ eqPt (o.1 ++ o.2.2.1.ϱm ++ bitsF 0 1) pt, o.2.2.1.cout)

/-- Claims `3 + ℓ`: `Ỹ_ℓ(r) = v_ℓ` (block `200 + ℓ` of `2^14` words). -/
def cTiedB (o : K.SpOut) (l : ℕ) : StackClaim6 :=
  (fun pt ↦ eqPt (o.1 ++ bitsF (200 + l) 9) pt, o.2.1.getD l 0)

/-- Claim 28 (link `Y`). -/
def cYB (lk : LinkOut) : StackClaim6 :=
  (fun pt ↦ ∑ l ∈ range 25, eqAtF (lk.1.drop 14) l * eqPt (lk.2.1.1 ++ bitsF (200 + l) 9) pt, lk.2.2.getD 0 0)

/-- Claim 29 (link `in`, SP lane `ℓ`: block `ℓ` of `2^14` words). -/
def cInB (lk : LinkOut) : StackClaim6 :=
  (fun pt ↦ ∑ l ∈ range 25, eqAtF (lk.1.drop 14) l * eqPt (lk.2.1.1 ++ bitsF l 9) pt, lk.2.2.getD 1 0)

/-- Claim 30 (link `M`): `Σ_ℓ ω_ℓ Σ_t eq(ρ'_13, t) Σ_{x<7168} eq(ρ'_{<13}, x)·M_t(x, ℓ)` at the stream words. -/
def cMB (lk : LinkOut) : StackClaim6 :=
  (fun pt ↦ ∑ i ∈ range 17 ×ˢ (range 2 ×ˢ range 7168), eqAtF (lk.1.drop 14) i.1 *
      (eqAtF [lk.2.1.1.getD 13 0] i.2.1 * eqAtF (lk.2.1.1.take 13) i.2.2) *
      eqPt (bitsF (17 * i.2.2 + i.1 + 2 ^ 18 * streamSlotB i.2.1) 23) pt,
    lk.2.2.getD 2 0)

/-- Claim 31 (link `X`): `Σ_ℓ ω_ℓ X̃_ℓ(ρ'_{<10} ‖ ρ'_13)` (block `1824 + ℓ` of `2^11` words). -/
def cXB (lk : LinkOut) : StackClaim6 :=
  (fun pt ↦ ∑ l ∈ range 17, eqAtF (lk.1.drop 14) l *
      eqPt (lk.2.1.1.take 10 ++ [lk.2.1.1.getD 13 0] ++ bitsF (1824 + l) 12) pt,
    lk.2.2.getD 3 0)

/-- **The shape-B sponge output**: the slices at `(pt, bits 0 on 1)` and claims 2–31. -/
def spSB (o : K.SpOut) (lk : LinkOut) : TreeOut :=
  ⟨⟨o.2.2.2.pt ++ bitsF 0 1, fun z ↦ o.2.2.2.s.getD z 0⟩,
    cOutB o :: ((List.range 25).map (cTiedB o) ++ [cYB lk, cInB lk, cMB lk, cXB lk])⟩

/-- **The shape-B sponge body**: multi-segment caller and core at `h = 14`, the two-half link, the placement. -/
def spongeBodyB : VerifierProgram TreeOut :=
  KB.spCaller6Multi 14 >>= fun o ↦ ksLinkProgE2H 13 10 contRowsB >>= fun lk ↦ pure (spSB o lk)

/-! ## The claims -/

/-- **The shape-B sponge claims give the multi-segment core's and the two-half link's** at 23 stack variables. -/
theorem claims_of_holdsB {o : K.SpOut} (hs : KB.SpongeShapeB 14 o) {lk : LinkOut}
    (hρ : lk.2.1.1.length = 14) {q : Stack} (hH : (spSB o lk).Holds 23 q) :
    KsClaimsE2H 13 10 (spOfB q) (fun x l ↦ yOfB q l x) (mOfB q) (xOfB q) (lk.1.drop 14) lk.2.1.1 lk.2.2 ∧
      KB.SpongeClaimsB 14 25 (spOfB q) (yOfB q) o := by
  obtain ⟨hr, -, -, -, hϱ, -, hpt, hsl⟩ := hs
  have hC : ∀ c ∈ (spSB o lk).claims, c.Holds 23 q := hH.2
  have hmem : ∀ c ∈ [cYB lk, cInB lk, cMB lk, cXB lk], c ∈ (spSB o lk).claims := fun c hc ↦
    List.mem_cons_of_mem _ (List.mem_append_right _ hc)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, fun i hi ↦ ?_⟩, fun l hl ↦ ?_⟩
  · have h := sum_holds (range 25) (fun l ↦ eqAtF (lk.1.drop 14) l)
      (fun l ↦ lk.2.1.1 ++ bitsF (200 + l) 9) (fun l _ ↦ by simp [hρ])
      (hC (cYB lk) (hmem _ (by simp)))
    rw [← h]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl' := Finset.mem_range.1 hl
    rw [blockN (m := 23) hρ rfl (by norm_num; omega), stepMleF_eq]
    rfl
  · have h := sum_holds (range 25) (fun l ↦ eqAtF (lk.1.drop 14) l)
      (fun l ↦ lk.2.1.1 ++ bitsF l 9) (fun l _ ↦ by simp [hρ])
      (hC (cInB lk) (hmem _ (by simp)))
    rw [← h]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl' := Finset.mem_range.1 hl
    rw [blockN (m := 23) hρ rfl (by norm_num; omega), stepMleF_eq]
    rfl
  · have h := sum_holds (range 17 ×ˢ (range 2 ×ˢ range 7168))
      (fun i ↦ eqAtF (lk.1.drop 14) i.1 * (eqAtF [lk.2.1.1.getD 13 0] i.2.1 * eqAtF (lk.2.1.1.take 13) i.2.2))
      (fun i ↦ bitsF (17 * i.2.2 + i.1 + 2 ^ 18 * streamSlotB i.2.1) 23) (fun i _ ↦ by simp)
      (hC (cMB lk) (hmem _ (by simp)))
    rw [← h, Finset.sum_product, show Lvm.KG.ksSplitN 13 10 = 7168 from ksSplit_eq]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl' := Finset.mem_range.1 hl
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht' := Finset.mem_range.1 ht
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx' := Finset.mem_range.1 hx
    rw [stepMleK_bits (by simp only [streamSlotB]; split <;> omega)]
    unfold mOfB
    ring
  · have h := sum_holds (range 17) (fun l ↦ eqAtF (lk.1.drop 14) l)
      (fun l ↦ lk.2.1.1.take 10 ++ [lk.2.1.1.getD 13 0] ++ bitsF (1824 + l) 12) (fun l _ ↦ by simp [hρ])
      (hC (cXB lk) (hmem _ (by simp)))
    rw [← h]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl' := Finset.mem_range.1 hl
    rw [blockN (m := 23) (by simp [hρ]) rfl (by norm_num; omega), stepMleF_eq]
    rfl
  · simp [hr, hϱ]
  · have h := pt_holds (p := o.1 ++ o.2.2.1.ϱm ++ bitsF 0 1) (by simp [hr, hϱ])
      (hC _ List.mem_cons_self)
    rw [blockN (m := 23) (h := 22) (by simp [hr, hϱ]) rfl (by norm_num)] at h
    simp only [mul_zero, add_zero] at h
    exact h
  · exact hpt
  · exact hsl
  · have h1 := hH.1 ⟨i, hi⟩
    simp only [spSB] at h1
    rw [← h1, Fin.sum_univ_eq_sum_range
      (fun x ↦ eqPt (o.2.2.2.pt ++ bitsF 0 1) (boolPt 23 x) * bitE (q x) i)]
    have hlen : (o.2.2.2.pt ++ bitsF 0 1 : List E2).length = 23 := by simp [hpt]
    rw [Finset.sum_congr rfl fun x _ ↦ by rw [eqPtN hlen]]
    refine (sum_block hpt (by norm_num : 0 < 2 ^ 1) (fun n ↦ bitE (q n) i)).trans ?_
    exact Finset.sum_congr rfl fun x _ ↦ by rw [K.bitE_eq]; simp [spOfB]
  · have h := pt_holds (p := o.1 ++ bitsF (200 + l) 9) (by simp [hr])
      (hC _ (List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_map.2 ⟨l, List.mem_range.2 hl, rfl⟩))))
    rw [blockN (m := 23) hr rfl (by norm_num; omega)] at h
    exact h

/-! ## The doom transfer -/

variable {β : Type} [Finite β] {C : List Ev → Set β}

open Classical in
/-- **The shape-B sponge body**: multi-segment caller and core at `h = 14` with the link relation carried,
the two-half link with the caller's claims carried, then the placement. -/
noncomputable def bodySpecB (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1) (stk : β → Stack)
    (R : β → Prop) :
    Spec spongeBodyB (Doomed C (fun q ↦ SGoodB (stk q) ∧ R q))
      (fun out hist ↦ Doomed C (fun q ↦ out.Holds 23 (stk q) ∧ R q) hist) εS 0 0 :=
  ((KB.spongeSpecMulti 14 25 (by norm_num) le_rfl C hst hcard (fun q ↦ spOfB (stk q))
      (fun q ↦ yOfB (stk q)) (fun q ↦ LinkRelB (stk q) ∧ R q) 0 zero_le).some.mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨h1, h2, h3, hR⟩ ↦ ⟨⟨h1, h2, h3⟩, hR⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun o ↦
  if hs : KB.SpongeShapeB 14 o then
    ((ksLinkSpecE2H hst hcard 13 10 (by norm_num) contRowsB contRowsB_nodup contRowsB_bounds
        (fun q ↦ spOfB (stk q)) (fun q x l ↦ yOfB (stk q) l x) (fun q ↦ mOfB (stk q))
        (fun q ↦ xOfB (stk q)) (fun q ↦ KB.SpongeClaimsB 14 25 (spOfB (stk q)) (yOfB (stk q)) o ∧ R q)
        (T := 0) zero_le).some.mono
      (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hl, hc, hR⟩ ↦ ⟨hc, hl, hR⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun lk ↦
    (Spec.ret (Post := fun out hist ↦ Doomed C (fun q ↦ out.Holds 23 (stk q) ∧ R q) hist)
        (spSB o lk)).mono
      (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hH, hR⟩ ↦
        ⟨(claims_of_holdsB hs hd.1 hH).1, (claims_of_holdsB hs hd.1 hH).2, hR⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hs hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-! ## The schedule and no commitment -/

/-- `link-in`: shape B's link items, `QK.linkItems` with `E(3)` (`Y, M, X`; `in` derived). -/
def linkItemsB (hk : ℕ) : List Item := rep (hk + 5) [.G 1] ++ (rep hk (rnd 2 2) ++ [.E 3])

theorem ksLinkH_follows (L : List V.Lev) (hh xl : ℕ) (rows : List ℕ) :
    Follows (ksLinkProgE2H hh xl rows) (opsOf L (linkItemsB (hh + 1))) := by
  refine QK.FollowsQ.follows (Q := fun _ ↦ True) ?_
  rw [linkItemsB, opsOf_append, opsOf_append]
  unfold ksLinkProgE2H
  exact QK.FollowsQ.bind (QK.fq_e2Samples L _ 1 _) fun _ _ ↦
    QK.FollowsQ.bind (QK.fq_sumcheck L _ 2 3 (by norm_num) (hh + 1) _)
    fun _ _ ↦ (QK.fq_e2Reads L 3).bind_nil fun _ _ ↦ QK.fq_req_ret _ trivial

/-- Shape B's sponge items: multi-segment caller and core at `h = 14`, the link at `h = 14`. -/
theorem spongePart_P17B : spongePartB P17B = KB.spItemsB 14 ++ linkItemsB 14 := by
  decide +kernel

/-- **The shape-B sponge body follows `spongePartB P17B`** (at any level list, e.g. `levsB P17B`). -/
theorem spongeBodyB_follows (L : List V.Lev) : Follows spongeBodyB (opsOf L (spongePartB P17B)) := by
  rw [spongePart_P17B, opsOf_append, ← List.append_nil (opsOf L (linkItemsB 14))]
  exact Follows.bind' (KB.spCaller6Multi_follows L 14 (by norm_num)) fun _ ↦
    Follows.bind' (ksLinkH_follows L 13 10 contRowsB) fun _ ↦ rfl

/-- **The shape-B sponge body commits nothing.** -/
theorem spongeBodyB_noCommit : Stmt.noCommit spongeBodyB := by
  refine QK.nc_of_follows (spongeBodyB_follows []) ?_
  rw [spongePart_P17B]
  refine QK.ops_nocap [] _ (QK.allS_append ?_ ?_)
  · rw [KB.spItemsB_eq]
    exact QK.allS_append (QK.allS_rep (by simp [QK.AllS, QK.simpleB]) _)
      (QK.allS_append (by simp [QK.AllS, QK.simpleB])
        (QK.allS_append (KB.allS_headB 14)
          (QK.allS_append (QK.allS_rep (QK.allS_rnd 2 2) _) (by simp [QK.AllS, QK.simpleB]))))
  · rw [linkItemsB]
    exact QK.allS_append (QK.allS_rep (by simp [QK.AllS, QK.simpleB]) _)
      (QK.allS_append (QK.allS_rep (QK.allS_rnd 2 2) _) (by simp [QK.AllS, QK.simpleB]))

end Lvm6.SPB
