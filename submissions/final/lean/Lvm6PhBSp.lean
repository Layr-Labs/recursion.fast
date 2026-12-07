-- New for H6 (shape B): the sponge phase of the pure-node proof (SPEC-B v1 §2 rows 3–5, §3.2, §4 claims 1–31): K1's
-- caller and core at `h = 14` (`spCaller6 14`, the generic `spongeSpec6 14 25`), the two-half link
-- `ksLinkProgE2H 13 10 (rowsH 13 contRows6)`, the output placed on shape B's stack of `2^23` words.
import Lvm6SpPhase
import Lvm6KsHHalf
import Lvm6Q2Place

/-!
# The shape-B sponge phase

Placements (SPEC-B §3.1; `Lvm6Q2Place.placeB`): `SP` (slots 8–11) word `x + 2^14·ℓ` at `x + 2^14·ℓ + 2^20·2`;
`Y` lane `ℓ` of row `x` at `x + 2^14·(192 + ℓ)`; child `t`'s stream word `17x + ℓ` at `17x + ℓ + 2^18·(14 + t)`;
`X(i, ℓ)` at `i + 2^11·(2^11 + ℓ)` (`i = i′ + 1024·t`).

* `SGoodB q`: `RegionValid 14` and `OutRel 14 25` on `SP`/`Y`, `SpongeLink 14 contRowsB` with `msgH 13 10`.
* `spSB o lk`: the slices at `(pt, bits 2 on 3)` and claims 1–31 of SPEC-B §4 at 23 variables.
* **`claims_of_holdsB`**, **`bodySpecB`**: from doom of `SGoodB ∧ R` to doom of "the claims hold ∧ R" (lead 0,
  `εS`); the core at `h = 14` is K1's generic `spongeSpec6 14 25`.
* `spongeBodyB_follows` against `P17B.spongePart`, `spongeBodyB_noCommit`.
-/

set_option autoImplicit false

namespace Lvm6.SPB

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front (Doomed Stable)
open LeanVM.Protocol.KeccakGkr (RegionValid)
open Lvm.E2V Lvm6.K Lvm6.SP Lvm6.KsH
open Lvm.ASM (εS)
open Finset

/-! ## Placements and the relation -/

/-- `SP` (slots 8–11, `2^20` words from `2^21`; word `x + 2^14·ℓ`). -/
def spOfB (q : Stack) (x : ℕ) : K := q (x + 2 ^ 20 * 2)

/-- `Y`'s lane `l` at row `x` (word `x + 2^14·(192 + l)`, from `3·2^20`). -/
def yOfB (q : Stack) (l x : ℕ) : K := q (x + 2 ^ 14 * (192 + l))

/-- Child `t`'s stream word `17x + l` (slot `14 + t`). -/
def mOfB (q : Stack) (t x l : ℕ) : K := q (17 * x + l + 2 ^ 18 * (14 + t))

/-- `X(i, l)` (slot 16, word `l·2^11 + i`). -/
def xOfB (q : Stack) (i l : ℕ) : K := q (i + 2 ^ 11 * (2 ^ 11 + l))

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
  RegionValid 14 (spOfB q) ∧ Lvm.KG.OutRel 14 25 (spOfB q) (yOfB q) ∧ LinkRelB q

/-! ## The program and its output -/

/-- Claim 2: `sp̃(r, ϱm) = c_out` (SP, selector 2 on 3 bits). -/
def cOutB (o : K.SpOut) : StackClaim6 :=
  (fun pt ↦ eqPt (o.1 ++ o.2.2.1.ϱm ++ bitsF 2 3) pt, o.2.2.1.cout)

/-- Claims `3 + ℓ`: `Ỹ_ℓ(r) = v_ℓ` (block `192 + ℓ` of `2^14` words). -/
def cTiedB (o : K.SpOut) (l : ℕ) : StackClaim6 :=
  (fun pt ↦ eqPt (o.1 ++ bitsF (192 + l) 9) pt, o.2.1.getD l 0)

/-- Claim 28 (link `Y`). -/
def cYB (lk : LinkOut) : StackClaim6 :=
  (fun pt ↦ ∑ l ∈ range 25, eqAtF (lk.1.drop 14) l * eqPt (lk.2.1.1 ++ bitsF (192 + l) 9) pt, lk.2.2.getD 0 0)

/-- Claim 29 (link `in`, SP lane `ℓ`: block `128 + ℓ`). -/
def cInB (lk : LinkOut) : StackClaim6 :=
  (fun pt ↦ ∑ l ∈ range 25, eqAtF (lk.1.drop 14) l * eqPt (lk.2.1.1 ++ bitsF (128 + l) 9) pt, lk.2.2.getD 1 0)

/-- Claim 30 (link `M`): `Σ_ℓ ω_ℓ Σ_t eq(ρ'_13, t) Σ_{x<7168} eq(ρ'_{<13}, x)·M_t(x, ℓ)` at the stream words. -/
def cMB (lk : LinkOut) : StackClaim6 :=
  (fun pt ↦ ∑ i ∈ range 17 ×ˢ (range 2 ×ˢ range 7168), eqAtF (lk.1.drop 14) i.1 *
      (eqAtF [lk.2.1.1.getD 13 0] i.2.1 * eqAtF (lk.2.1.1.take 13) i.2.2) *
      eqPt (bitsF (17 * i.2.2 + i.1 + 2 ^ 18 * (14 + i.2.1)) 23) pt,
    lk.2.2.getD 2 0)

/-- Claim 31 (link `X`): `Σ_ℓ ω_ℓ X̃_ℓ(ρ'_{<10} ‖ ρ'_13)` (block `2^11 + ℓ` of `2^11` words). -/
def cXB (lk : LinkOut) : StackClaim6 :=
  (fun pt ↦ ∑ l ∈ range 17, eqAtF (lk.1.drop 14) l *
      eqPt (lk.2.1.1.take 10 ++ [lk.2.1.1.getD 13 0] ++ bitsF (2 ^ 11 + l) 12) pt,
    lk.2.2.getD 3 0)

/-- **The shape-B sponge output**: the slices at `(pt, bits 2 on 3)` and claims 2–31 (SPEC-B §4 order). -/
def spSB (o : K.SpOut) (lk : LinkOut) : TreeOut :=
  ⟨⟨o.2.2.2.pt ++ bitsF 2 3, fun z ↦ o.2.2.2.s.getD z 0⟩,
    cOutB o :: ((List.range 25).map (cTiedB o) ++ [cYB lk, cInB lk, cMB lk, cXB lk])⟩

/-- **The shape-B sponge body**: the caller and core at `h = 14`, the two-half link, the placement. -/
def spongeBodyB : VerifierProgram TreeOut :=
  K.spCaller6 14 >>= fun o ↦ ksLinkProgE2H 13 10 contRowsB >>= fun lk ↦ pure (spSB o lk)

/-! ## The claims -/

/-- **The shape-B sponge claims give K1's and the two-half link's** at 23 stack variables. -/
theorem claims_of_holdsB {o : K.SpOut} (hs : K.SpongeShape 14 o) {lk : LinkOut}
    (hρ : lk.2.1.1.length = 14) {q : Stack} (hH : (spSB o lk).Holds 23 q) :
    KsClaimsE2H 13 10 (spOfB q) (fun x l ↦ yOfB q l x) (mOfB q) (xOfB q) (lk.1.drop 14) lk.2.1.1 lk.2.2 ∧
      K.SpongeClaims 14 25 (spOfB q) (yOfB q) o := by
  obtain ⟨hr, -, -, -, hϱ, -, hpt, hsl⟩ := hs
  have hC : ∀ c ∈ (spSB o lk).claims, c.Holds 23 q := hH.2
  have hmem : ∀ c ∈ [cYB lk, cInB lk, cMB lk, cXB lk], c ∈ (spSB o lk).claims := fun c hc ↦
    List.mem_cons_of_mem _ (List.mem_append_right _ hc)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, fun i hi ↦ ?_⟩, fun l hl ↦ ?_⟩
  · have h := sum_holds (range 25) (fun l ↦ eqAtF (lk.1.drop 14) l)
      (fun l ↦ lk.2.1.1 ++ bitsF (192 + l) 9) (fun l _ ↦ by simp [hρ])
      (hC (cYB lk) (hmem _ (by simp)))
    rw [← h]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl' := Finset.mem_range.1 hl
    rw [blockN (m := 23) hρ rfl (by norm_num; omega), stepMleF_eq]
    rfl
  · have h := sum_holds (range 25) (fun l ↦ eqAtF (lk.1.drop 14) l)
      (fun l ↦ lk.2.1.1 ++ bitsF (128 + l) 9) (fun l _ ↦ by simp [hρ])
      (hC (cInB lk) (hmem _ (by simp)))
    rw [← h]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl' := Finset.mem_range.1 hl
    rw [blockN (m := 23) hρ rfl (by norm_num; omega), stepMleF_eq]
    congr 2
    funext x
    unfold spOfB
    congr 1
    ring
  · have h := sum_holds (range 17 ×ˢ (range 2 ×ˢ range 7168))
      (fun i ↦ eqAtF (lk.1.drop 14) i.1 * (eqAtF [lk.2.1.1.getD 13 0] i.2.1 * eqAtF (lk.2.1.1.take 13) i.2.2))
      (fun i ↦ bitsF (17 * i.2.2 + i.1 + 2 ^ 18 * (14 + i.2.1)) 23) (fun i _ ↦ by simp)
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
    rw [stepMleK_bits (by norm_num; interval_cases t <;> omega)]
    unfold mOfB
    ring
  · have h := sum_holds (range 17) (fun l ↦ eqAtF (lk.1.drop 14) l)
      (fun l ↦ lk.2.1.1.take 10 ++ [lk.2.1.1.getD 13 0] ++ bitsF (2 ^ 11 + l) 12) (fun l _ ↦ by simp [hρ])
      (hC (cXB lk) (hmem _ (by simp)))
    rw [← h]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl' := Finset.mem_range.1 hl
    rw [blockN (m := 23) (by simp [hρ]) rfl (by norm_num; omega), stepMleF_eq]
    rfl
  · simp [hr, hϱ]
  · have h := pt_holds (p := o.1 ++ o.2.2.1.ϱm ++ bitsF 2 3) (by simp [hr, hϱ])
      (hC _ List.mem_cons_self)
    rw [blockN (m := 23) (h := 20) (by simp [hr, hϱ]) rfl (by norm_num)] at h
    exact h
  · exact hpt
  · exact hsl
  · have h1 := hH.1 ⟨i, hi⟩
    simp only [spSB] at h1
    rw [← h1, Fin.sum_univ_eq_sum_range
      (fun x ↦ eqPt (o.2.2.2.pt ++ bitsF 2 3) (boolPt 23 x) * bitE (q x) i)]
    have hlen : (o.2.2.2.pt ++ bitsF 2 3 : List E2).length = 23 := by simp [hpt]
    rw [Finset.sum_congr rfl fun x _ ↦ by rw [eqPtN hlen]]
    refine (sum_block hpt (by norm_num : 2 < 2 ^ 3) (fun n ↦ bitE (q n) i)).trans ?_
    exact Finset.sum_congr rfl fun x _ ↦ by rw [K.bitE_eq]; rfl
  · have h := pt_holds (p := o.1 ++ bitsF (192 + l) 9) (by simp [hr])
      (hC _ (List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_map.2 ⟨l, List.mem_range.2 hl, rfl⟩))))
    rw [blockN (m := 23) hr rfl (by norm_num; omega)] at h
    exact h

/-! ## The doom transfer -/

variable {β : Type} [Finite β] {C : List Ev → Set β}

open Classical in
/-- **The shape-B sponge body**: K1's caller and core at `h = 14` with the link relation carried, the two-half link
with the caller's claims carried, then the placement. -/
noncomputable def bodySpecB (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1) (stk : β → Stack)
    (R : β → Prop) :
    Spec spongeBodyB (Doomed C (fun q ↦ SGoodB (stk q) ∧ R q))
      (fun out hist ↦ Doomed C (fun q ↦ out.Holds 23 (stk q) ∧ R q) hist) εS 0 0 :=
  ((K.spongeSpec6 14 25 (by norm_num) le_rfl C hst hcard (fun q ↦ spOfB (stk q))
      (fun q ↦ yOfB (stk q)) (fun q ↦ LinkRelB (stk q) ∧ R q) 0 zero_le).some.mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨h1, h2, h3, hR⟩ ↦ ⟨⟨h1, h2, h3⟩, hR⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun o ↦
  if hs : K.SpongeShape 14 o then
    ((ksLinkSpecE2H hst hcard 13 10 (by norm_num) contRowsB contRowsB_nodup contRowsB_bounds
        (fun q ↦ spOfB (stk q)) (fun q x l ↦ yOfB (stk q) l x) (fun q ↦ mOfB (stk q))
        (fun q ↦ xOfB (stk q)) (fun q ↦ K.SpongeClaims 14 25 (spOfB (stk q)) (yOfB (stk q)) o ∧ R q)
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

theorem ksLinkH_follows (L : List V.Lev) (hh xl : ℕ) (rows : List ℕ) :
    Follows (ksLinkProgE2H hh xl rows) (opsOf L (QK.linkItems (hh + 1))) := by
  refine QK.FollowsQ.follows (Q := fun _ ↦ True) ?_
  rw [QK.linkItems_eq, opsOf_append, opsOf_append]
  unfold ksLinkProgE2H
  exact QK.FollowsQ.bind (QK.fq_e2Samples L _ 1 _) fun _ _ ↦
    QK.FollowsQ.bind (QK.fq_sumcheck L _ 2 3 (by norm_num) (hh + 1) _)
    fun _ _ ↦ (QK.fq_e2Reads L 4).bind_nil fun _ _ ↦ QK.fq_req_ret _ trivial

/-- Shape B's sponge items: the caller and core at `h = 14`, the link at `h = 14`. -/
theorem spongePart_P17B : P17B.spongePart = QK.spItems 14 ++ QK.linkItems 14 := by
  simp only [Shape.spongePart, QK.spItems, QK.spCallerItems, QK.coreItems, QK.linkItems, List.append_assoc]
  rfl

/-- **The shape-B sponge body follows `P17B.spongePart`** (at any level list, e.g. `levsB P17B`). -/
theorem spongeBodyB_follows (L : List V.Lev) : Follows spongeBodyB (opsOf L P17B.spongePart) := by
  rw [spongePart_P17B, opsOf_append, ← List.append_nil (opsOf L (QK.linkItems 14))]
  exact Follows.bind' (QK.spCaller6_follows L 14 (by norm_num)) fun _ ↦
    Follows.bind' (ksLinkH_follows L 13 10 contRowsB) fun _ ↦ rfl

/-- **The shape-B sponge body commits nothing.** -/
theorem spongeBodyB_noCommit : Stmt.noCommit spongeBodyB := by
  have h : spongeBodyB.NoCommit := by
    unfold spongeBodyB
    refine nc_bind' (nc_spCaller6 14) fun _ ↦ nc_bind' ?_ fun _ ↦ nc_ret _
    unfold ksLinkProgE2H
    exact nc_bind' (nc_e2Samples _ _) fun _ ↦ nc_bind' (nc_sumcheckE2 _ _ _ _) fun _ ↦
      nc_bind' (nc_e2Reads _) fun _ ↦ nc_bind' (nc_require _) fun _ ↦ nc_ret _
  exact fun _ _ hl ↦ h.reach_commits hl

end Lvm6.SPB
