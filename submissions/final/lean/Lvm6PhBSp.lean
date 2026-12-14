import R16Phases
-- New for H6 (shape B): the sponge phase of the pure-node proof (SPEC-B v1 §2 rows 3–5, §3.2, §4, now claims 1–4): K1's
-- caller and core at `h = 14` (`spCaller6Multi 14`, `spongeSpecMulti 14 25`), the two-half link (`b1-link`: its
-- coordinates only, `ksLinkProgB 13`; the zero test is claim 4), the output placed on shape B's stack of `2^23` words.
import Lvm6SpPhase
import Lvm6KsHHalf
import Lvm6Q2Place
import Lvm6KMultiSponge

/-!
# The shape-B sponge phase (`D = 3, S = 8` multi-segment GKR, tight spare-slot packing)

Placements (`Lvm6Q2Place.placeB`): `SP` (slots 0–15, `2^22` words from `0`, active sub-slots `0..199`) word
`x + 2^14·ℓ` at `x + 2^14·ℓ`; `Y` lane `ℓ` of row `x` at `x + 2^14·(200 + ℓ)`; child `t`'s stream word `17x + ℓ`
at `17x + ℓ + 2^18·streamSlotB t` (`15` for `t = 0`, `16` for `t = 1`); `X(i, ℓ)` at `i + 2^11·(1824 + ℓ)`
(`i = i′ + 1024·t`).

* `SGoodB q`: `KB.RegionValidB 14` and `OutRel 14 25` on `SP`/`Y`, `SpongeLink 14 contRowsB` with `msgH 13 10`.
* `spSB o kc`: the slices at `(pt, bits 0 on 1)` and claims 2–4 at 23 variables (`b1-link`: claim 4, `cLinkB`, is
  the link's zero test at `kc = ρ ‖ λ`, value 0).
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

/-- Stream slot of child `t` (`15` for copy A inside SP spare sub-slots `240..255`, `16` for copy B). -/
def streamSlotB (t : ℕ) : ℕ := if t = 0 then 15 else 16

/-- `SP` (slots 0–15, `2^22` words from `0`; word `x + 2^14·ℓ`). -/
def spOfB (q : Stack) (x : ℕ) : K := q x

/-- `Y`'s lane `l` at row `x` (sub-slot `200 + l` of `2^14` words). -/
def yOfB (q : Stack) (l x : ℕ) : K := q (x + 2 ^ 14 * (200 + l))

/-- Child `t`'s stream word `17x + l` (slot `streamSlotB t`) for the rows `x < 4096`; `0` from row 4096 on
(C36: the rows `4096 ≤ x < 7168` of a half absorb zero whatever the stack holds above stream word `69,632`). -/
def mOfB (q : Stack) (t x l : ℕ) : K := if x < 4096 then q (17 * x + l + 2 ^ 18 * streamSlotB t) else 0

/-- `X(i, l)` (sub-blocks `1824 + l` of `2^11` words, from `228·2^14 = 57·2^16`). -/
def xOfB (q : Stack) (i l : ℕ) : K := q (i + 2 ^ 11 * (1824 + l))

/-- The continuation rows of both halves. -/
def contRowsB : List ℕ := rowsH 13 (contRowsP Node.R14.placement24)

theorem contRowsB_bounds : ∀ i ∈ contRowsB, 1 ≤ i ∧ i < 2 ^ 14 := by
  intro i hi
  simp only [contRowsB, rowsH, List.mem_append, List.mem_map] at hi
  rcases hi with h | ⟨r, hr, rfl⟩
  · have := contRows24_bounds i h; omega
  · have := contRows24_bounds r hr; omega

theorem contRowsB_nodup : contRowsB.Nodup := by
  unfold contRowsB rowsH
  refine List.nodup_append.2 ⟨contRows24_nodup, contRows24_nodup.map fun a b h ↦ by simpa using h, ?_⟩
  intro a ha b hb
  simp only [List.mem_map] at hb
  obtain ⟨r, hr, rfl⟩ := hb
  have h1 := contRows24_bounds a ha
  have h2 := contRows24_bounds r hr
  omega

/-- The two-half sponge link on the stack. -/
def LinkRelB (q : Stack) : Prop :=
  Lvm.KG.SpongeLink 14 contRowsB (spOfB q) (fun i l ↦ yOfB q l i) (msgH 13 10 (mOfB q) (xOfB q))

/-- **The sponge relation of a shape-B stack.** -/
def SGoodB (q : Stack) : Prop :=
  KB.RegionValidB 14 (spOfB q) ∧ Lvm.KG.OutRel 14 25 (spOfB q) (yOfB q) ∧ LinkRelB q

/-! ## The program and its output -/

/-- Claim 2 (`b1-mid`): `Σ_{m<7, ℓ<25} eq(r_seg, m)·eq(r_lane, ℓ)·sp̃(r, slot 25(m+1)+ℓ) = c_st` (SP, the
committed middle states, slot `25(m+1)+ℓ < 2^8` and selector 0 on the 9 bits above `r`). -/
def cOutB (o : K.SpOut) : StackClaim6 :=
  (fun pt ↦ ∑ i ∈ range 7 ×ˢ range 25, eqAtF (o.2.2.1.sl.take 3) i.1 * eqAtF (o.2.2.1.sl.drop 3) i.2 *
      eqPt (o.1 ++ bitsF (25 * (i.1 + 1) + i.2) 9) pt,
    o.2.2.1.cout)

/-- One opening at the caller's instance and lane point. -/
def cTiedB (o : K.SpOut) : StackClaim6 :=
  (fun pt ↦ ∑ l ∈ range 25, eqAtF (o.2.1.drop 1) l * eqPt (o.1 ++ bitsF (200 + l) 9) pt, o.2.1.getD 0 0)

/-- `b1-link`: the link's coordinates `ρ ‖ λ` as a `LinkOut` (`ρ' := ρ`; no values) for the weights below. -/
def lkOfB (kc : List E2) : LinkOut := (kc, (kc.take 14, 0), [])

/-- Link `in` at `ρ` (SP lane `ℓ`: block `ℓ` of `2^14` words). -/
def cInB (lk : LinkOut) : StackClaim6 :=
  (fun pt ↦ ∑ l ∈ range 25, eqAtF (lk.1.drop 14) l * eqPt (lk.2.1.1 ++ bitsF l 9) pt, lk.2.2.getD 1 0)

/-- Link `M`: `Σ_ℓ ω_ℓ Σ_t eq(ρ_13, t) Σ_{x<4096} eq(ρ_{<13}, x)·M_t(x, ℓ)` at the stream words (C36: `mOfB` is
`0` from row 4096 on, so the rows `4096 ≤ x < 7168` carry no weight). -/
def cMB (lk : LinkOut) : StackClaim6 :=
  (fun pt ↦ ∑ i ∈ range 17 ×ˢ (range 2 ×ˢ range 4096), eqAtF (lk.1.drop 14) i.1 *
      (eqAtF [lk.2.1.1.getD 13 0] i.2.1 * eqAtF (lk.2.1.1.take 13) i.2.2) *
      eqPt (bitsF (17 * i.2.2 + i.1 + 2 ^ 18 * streamSlotB i.2.1) 23) pt,
    lk.2.2.getD 2 0)

/-- Link `X`: `Σ_ℓ ω_ℓ X̃_ℓ(ρ_{<10} ‖ ρ_13)` (block `1824 + ℓ` of `2^11` words). -/
def cXB (lk : LinkOut) : StackClaim6 :=
  (fun pt ↦ ∑ l ∈ range 17, eqAtF (lk.1.drop 14) l *
      eqPt (lk.2.1.1.take 10 ++ [lk.2.1.1.getD 13 0] ++ bitsF (1824 + l) 12) pt,
    lk.2.2.getD 3 0)

/-- Link `Y` shifted: `Σ_{k, ℓ} Sc(ρ, k)·ω_ℓ·Y_ℓ(k)` (`Sc(ρ, k) = [k + 1 ∈ rows]·eq(ρ, k + 1)`, block `200 + ℓ`). -/
def wYB (kc : List E2) (pt : List E2) : E2 :=
  ∑ i ∈ range (2 ^ 14) ×ˢ range 25, scKF contRowsB (kc.take 14) i.1 * eqAtF (kc.drop 14) i.2 *
    eqPt (bitsF i.1 14 ++ bitsF (200 + i.2) 9) pt

/-- **Claim 4 (`b1-link`)**: the link's zero test at `(ρ, λ)` as one stack claim of value 0 (`KsH.LinkSumB`):
shifted `Y`, `in`, `M`, and the selector `Π_{10 ≤ j < 13} ρ_j` times `X`. -/
def cLinkB (kc : List E2) : StackClaim6 :=
  (fun pt ↦ wYB kc pt + (cInB (lkOfB kc)).1 pt + (cMB (lkOfB kc)).1 pt +
      selXHF 13 10 (kc.take 14) * (cXB (lkOfB kc)).1 pt, 0)

/-- **The shape-B sponge output**: the slices at `(pt, bits 0 on 1)` and claims 2–4. -/
def spSB (o : K.SpOut) (kc : List E2) : TreeOut :=
  ⟨⟨o.2.2.2.pt ++ bitsF 0 1, fun z ↦ o.2.2.2.s.getD z 0⟩,
    cOutB o :: (cTiedB o :: [cLinkB kc])⟩

/-- **The shape-B sponge body**: multi-segment caller and core at `h = 14`, the two-half link (`b1-link`: its
coordinates only), the placement. -/
def spongeBodyB : VerifierProgram TreeOut :=
  KB.spCaller6Multi 14 >>= fun o ↦ ksLinkProgB 13 >>= fun kc ↦ pure (spSB o kc)

/-! ## The claims -/

/-- A sum of point weights' value (`sum_holds` as an equation). -/
theorem sum_val {m : ℕ} {ι : Type} (s : Finset ι) (a : ι → E2) (p : ι → List E2)
    (hp : ∀ i ∈ s, (p i).length = m) (q : Stack) :
    ∑ x : Fin (2 ^ m), (∑ i ∈ s, a i * eqPt (p i) (boolPt m x)) * algebraMap K E2 (q x) =
      ∑ i ∈ s, a i * stepMleK m (p i) q :=
  (sum_holds s a p hp (q := q)
    (v := ∑ x : Fin (2 ^ m), (∑ i ∈ s, a i * eqPt (p i) (boolPt m x)) * algebraMap K E2 (q x))
    (by unfold StackClaim6.Holds; rfl)).symm

/-- C36: the link's `M` sum over the rows below the split is the sum over the rows below 4096 of the stream words
(`mOfB` is `0` on the rest). -/
theorem mOfB_sum (q : Stack) (t l : ℕ) (a : List E2) :
    ∑ x ∈ range 7168, eqAtF a x * kF (mOfB q t x l) =
      ∑ x ∈ range 4096, eqAtF a x * kF (q (17 * x + l + 2 ^ 18 * streamSlotB t)) := by
  rw [← Finset.sum_range_add_sum_Ico _ (show 4096 ≤ 7168 by norm_num)]
  have h0 : ∑ x ∈ Finset.Ico 4096 7168, eqAtF a x * kF (mOfB q t x l) = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      have hx' := (Finset.mem_Ico.1 hx).1
      rw [mOfB, if_neg (by omega)]
      simp only [kF, map_zero, mul_zero]
  rw [h0, add_zero]
  exact Finset.sum_congr rfl fun x hx ↦ by rw [mOfB, if_pos (Finset.mem_range.1 hx)]

/-- **The shape-B sponge claims give the multi-segment core's and the two-half link's** at 23 stack variables. -/
theorem claims_of_holdsB {o : K.SpOut} (hs : KB.SpongeShapeB 14 o) {kc : List E2}
    (hc : kc.length = 13 + 1 + 5) {q : Stack} (hH : (spSB o kc).Holds 23 q) :
    KsH.LinkSumB 13 10 contRowsB (spOfB q) (fun x l ↦ yOfB q l x) (mOfB q) (xOfB q) kc ∧
      KB.SpongeClaimsB 14 25 (spOfB q) (yOfB q) o := by
  obtain ⟨hr, -, -, -, -, hpt, hsl⟩ := hs
  have hρ : (kc.take 14).length = 14 := by simp [hc]
  have hC : ∀ c ∈ (spSB o kc).claims, c.Holds 23 q := hH.2
  refine ⟨?_, ?_, ⟨?_, ?_, fun i hi ↦ ?_⟩, ?_⟩
  · have hL := hC (cLinkB kc) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    unfold StackClaim6.Holds at hL
    simp only [cLinkB, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum] at hL
    have eA := sum_val (m := 23) (range (2 ^ 14) ×ˢ range 25)
      (fun i ↦ scKF contRowsB (kc.take 14) i.1 * eqAtF (kc.drop 14) i.2)
      (fun i ↦ bitsF i.1 14 ++ bitsF (200 + i.2) 9) (fun i _ ↦ by simp) q
    have eB := sum_val (m := 23) (range 25) (fun l ↦ eqAtF (kc.drop 14) l)
      (fun l ↦ kc.take 14 ++ bitsF l 9) (fun l _ ↦ by simp [hρ]) q
    have eC := sum_val (m := 23) (range 17 ×ˢ (range 2 ×ˢ range 4096))
      (fun i ↦ eqAtF (kc.drop 14) i.1 * (eqAtF [(kc.take 14).getD 13 0] i.2.1 * eqAtF ((kc.take 14).take 13) i.2.2))
      (fun i ↦ bitsF (17 * i.2.2 + i.1 + 2 ^ 18 * streamSlotB i.2.1) 23) (fun i _ ↦ by simp) q
    have eD := sum_val (m := 23) (range 17) (fun l ↦ eqAtF (kc.drop 14) l)
      (fun l ↦ (kc.take 14).take 10 ++ [(kc.take 14).getD 13 0] ++ bitsF (1824 + l) 12)
      (fun l _ ↦ by simp [hρ]) q
    have vA : ∑ i ∈ range (2 ^ 14) ×ˢ range 25, scKF contRowsB (kc.take 14) i.1 * eqAtF (kc.drop 14) i.2 *
        stepMleK 23 (bitsF i.1 14 ++ bitsF (200 + i.2) 9) q =
        ∑ l ∈ range 25, eqAtF (kc.drop 14) l *
          ∑ k ∈ range (2 ^ (13 + 1)), scKF contRowsB (kc.take (13 + 1)) k * kF (yOfB q l k) := by
      rw [Finset.sum_product, Finset.sum_comm]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hl' := Finset.mem_range.1 hl
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' := Finset.mem_range.1 hk
      rw [blockN (m := 23) (bitsF_length _ _) rfl (by norm_num; omega), stepMleK_bits hk']
      unfold yOfB
      ring
    have vB : ∑ l ∈ range 25, eqAtF (kc.drop 14) l * stepMleK 23 (kc.take 14 ++ bitsF l 9) q =
        ∑ l ∈ range 25, eqAtF (kc.drop (13 + 1)) l *
          stepMleF (13 + 1) (kc.take (13 + 1)) (fun x ↦ spOfB q (x + 2 ^ (13 + 1) * l)) := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hl' := Finset.mem_range.1 hl
      rw [blockN (m := 23) hρ rfl (by norm_num; omega), stepMleF_eq]
      rfl
    have vC : ∑ i ∈ range 17 ×ˢ (range 2 ×ˢ range 4096), eqAtF (kc.drop 14) i.1 *
        (eqAtF [(kc.take 14).getD 13 0] i.2.1 * eqAtF ((kc.take 14).take 13) i.2.2) *
        stepMleK 23 (bitsF (17 * i.2.2 + i.1 + 2 ^ 18 * streamSlotB i.2.1) 23) q =
        ∑ l ∈ range 17, eqAtF (kc.drop (13 + 1)) l * ∑ t ∈ range 2, eqAtF [(kc.take (13 + 1)).getD 13 0] t *
          ∑ x ∈ range (Lvm.KG.ksSplitN 13 10), eqAtF ((kc.take (13 + 1)).take 13) x * kF (mOfB q t x l) := by
      rw [Finset.sum_product, show Lvm.KG.ksSplitN 13 10 = 7168 from ksSplit_eq]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hl' := Finset.mem_range.1 hl
      rw [Finset.sum_product, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have ht' := Finset.mem_range.1 ht
      rw [mOfB_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx' := Finset.mem_range.1 hx
      rw [stepMleK_bits (by simp only [streamSlotB]; split <;> omega)]
      ring
    have vD : ∑ l ∈ range 17, eqAtF (kc.drop 14) l *
        stepMleK 23 ((kc.take 14).take 10 ++ [(kc.take 14).getD 13 0] ++ bitsF (1824 + l) 12) q =
        ∑ l ∈ range 17, eqAtF (kc.drop (13 + 1)) l *
          stepMleF (10 + 1) ((kc.take (13 + 1)).take 10 ++ [(kc.take (13 + 1)).getD 13 0]) (fun j ↦ xOfB q j l) := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hl' := Finset.mem_range.1 hl
      rw [blockN (m := 23) (by simp [hρ]) rfl (by norm_num; omega), stepMleF_eq]
      rfl
    unfold KsH.LinkSumB
    simp only [wYB, cInB, cMB, cXB, lkOfB] at hL
    linear_combination hL - eA - eB - eC - selXHF 13 10 (kc.take 14) * eD - vA - vB - vC -
      selXHF 13 10 (kc.take 14) * vD
  · have h := sum_holds (range 7 ×ˢ range 25)
      (fun i ↦ eqAtF (o.2.2.1.sl.take 3) i.1 * eqAtF (o.2.2.1.sl.drop 3) i.2)
      (fun i ↦ o.1 ++ bitsF (25 * (i.1 + 1) + i.2) 9) (fun i _ ↦ by simp [hr])
      (hC _ List.mem_cons_self)
    rw [← h, KB.MidSumB, Finset.sum_product]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm' := Finset.mem_range.1 hm
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl' := Finset.mem_range.1 hl
    rw [blockN (m := 23) hr rfl (by norm_num; omega)]
    unfold spOfB
    ring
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
  · have h := sum_holds (range 25) (fun l ↦ eqAtF (o.2.1.drop 1) l)
      (fun l ↦ o.1 ++ bitsF (200 + l) 9) (fun l _ ↦ by simp [hr])
      (hC (cTiedB o) (List.mem_cons_of_mem _ List.mem_cons_self))
    rw [← h]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl' := Finset.mem_range.1 hl
    rw [blockN (m := 23) hr rfl (by norm_num; omega)]
    rfl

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
    ((ksLinkSpecB hst hcard 13 10 (by norm_num) contRowsB contRowsB_bounds
        (fun q ↦ spOfB (stk q)) (fun q x l ↦ yOfB (stk q) l x) (fun q ↦ mOfB (stk q))
        (fun q ↦ xOfB (stk q)) (fun q ↦ KB.SpongeClaimsB 14 25 (spOfB (stk q)) (yOfB (stk q)) o ∧ R q)).some.mono
      (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hl, hc, hR⟩ ↦ ⟨hc, hl, hR⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun kc ↦
    (Spec.ret (Post := fun out hist ↦ Doomed C (fun q ↦ out.Holds 23 (stk q) ∧ R q) hist)
        (spSB o kc)).mono
      (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hH, hR⟩ ↦
        ⟨(claims_of_holdsB hs hd.1 hH).1, (claims_of_holdsB hs hd.1 hH).2, hR⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hs hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-! ## The schedule and no commitment -/

/-- `b1-link`: shape B's link items, the coordinates only (`ρ ‖ λ`, `G(1)` each). -/
def linkItemsB (hk : ℕ) : List Item := rep (hk + 5) [.G 1]

theorem ksLinkB_follows (L : List V.Lev) (hh : ℕ) :
    Follows (ksLinkProgB hh) (opsOf L (linkItemsB (hh + 1))) :=
  (QK.fq_e2Samples L _ 1 _).follows

/-- Shape B's sponge items: multi-segment caller and core at `h = 14`, the link at `h = 14`. -/
theorem spongePart_P17B : spongePartB P17B = KB.spItemsB 14 ++ linkItemsB 14 := by
  decide +kernel

/-- **The shape-B sponge body follows `spongePartB P17B`** (at any level list, e.g. `levsB P17B`). -/
theorem spongeBodyB_follows (L : List V.Lev) : Follows spongeBodyB (opsOf L (spongePartB P17B)) := by
  rw [spongePart_P17B, opsOf_append, ← List.append_nil (opsOf L (linkItemsB 14))]
  exact Follows.bind' (KB.spCaller6Multi_follows L 14 (by norm_num)) fun _ ↦
    Follows.bind' (ksLinkB_follows L 13) fun _ ↦ rfl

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
    exact QK.allS_rep (by simp [QK.AllS, QK.simpleB]) _

end Lvm6.SPB
